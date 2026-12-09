import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin

/-- The coefficient ring with independent Potts variables `q` and `v`. -/
abbrev ChangShrockHoneycomb.Coeff := MvPolynomial (Fin 2) ℤ

noncomputable def ChangShrockHoneycomb.q : ChangShrockHoneycomb.Coeff := MvPolynomial.X 0
noncomputable def ChangShrockHoneycomb.v : ChangShrockHoneycomb.Coeff := MvPolynomial.X 1

/-- Adjacency on the cyclic slice, including the bond across the seam. -/
def ChangShrockHoneycomb.Adjacent {L : ℕ} (i j : Fin L) : Prop :=
  (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val

/-- Zero denotes the unmarked singleton. A degree `L - 1` state either has all
singletons or one adjacent double block carrying a single mark. -/
def ChangShrockHoneycomb.Native (L : ℕ) [NeZero L] (f : Fin L → Fin L) : Prop :=
  (∃ σ : Equiv.Perm (Fin L), f = σ) ∨
  ∃ (σ : Equiv.Perm (Fin L)) (i j : Fin L),
    i ≠ j ∧ ChangShrockHoneycomb.Adjacent i j ∧ σ i = 0 ∧
      f = Function.update (σ : Fin L → Fin L) i (σ j)

abbrev ChangShrockHoneycomb.State (L : ℕ) [NeZero L] :=
  {f : Fin L → Fin L // ChangShrockHoneycomb.Native L f}

abbrev ChangShrockHoneycomb.Space (L : ℕ) [NeZero L] :=
  ChangShrockHoneycomb.State L →₀ ChangShrockHoneycomb.Coeff

/-- A basis vector, with configurations outside the degree block mapped to zero. -/
noncomputable def ChangShrockHoneycomb.ket {L : ℕ} [NeZero L]
    (f : Fin L → Fin L) : ChangShrockHoneycomb.Space L :=
  open Classical in
  if h : ChangShrockHoneycomb.Native L f then Finsupp.single ⟨f, h⟩ 1 else 0

/-- Join the components of two sites, preserving the degree. -/
noncomputable def ChangShrockHoneycomb.join {L : ℕ} [NeZero L] (i j : Fin L) :
    Module.End ChangShrockHoneycomb.Coeff (ChangShrockHoneycomb.Space L) :=
  Finsupp.linearCombination ChangShrockHoneycomb.Coeff fun s =>
    if s.val i = s.val j then Finsupp.single s 1
    else if s.val i = 0 then ChangShrockHoneycomb.ket (Function.update s.val i (s.val j))
    else if s.val j = 0 then ChangShrockHoneycomb.ket (Function.update s.val j (s.val i))
    else 0

/-- Detach a site, weighting a closed unmarked component by `q`. -/
noncomputable def ChangShrockHoneycomb.detach {L : ℕ} [NeZero L] (i : Fin L) :
    Module.End ChangShrockHoneycomb.Coeff (ChangShrockHoneycomb.Space L) :=
  Finsupp.linearCombination ChangShrockHoneycomb.Coeff fun s =>
    if s.val i = 0 then ChangShrockHoneycomb.q • Finsupp.single s 1
    else if ∃ j, j ≠ i ∧ s.val j = s.val i then
      ChangShrockHoneycomb.ket (Function.update s.val i 0)
    else 0

/-- The longitudinal product of equation (2.34), in increasing site order. -/
noncomputable def ChangShrockHoneycomb.vertical (L : ℕ) [NeZero L] :
    Module.End ChangShrockHoneycomb.Coeff (ChangShrockHoneycomb.Space L) :=
  (List.ofFn fun i : Fin L =>
    ChangShrockHoneycomb.v • (1 : Module.End ChangShrockHoneycomb.Coeff
      (ChangShrockHoneycomb.Space L)) + ChangShrockHoneycomb.detach i).prod

/-- The first and second transverse products of equation (2.34), using zero-based sites. -/
noncomputable def ChangShrockHoneycomb.horizontal (L : ℕ) [NeZero L] (second : Bool) :
    Module.End ChangShrockHoneycomb.Coeff (ChangShrockHoneycomb.Space L) :=
  (List.ofFn fun k : Fin (L / 2) =>
    (1 : Module.End ChangShrockHoneycomb.Coeff (ChangShrockHoneycomb.Space L)) +
      ChangShrockHoneycomb.v •
        ChangShrockHoneycomb.join (Fin.ofNat L (2 * k.val + if second then 1 else 0))
          (Fin.ofNat L (2 * k.val + (if second then 1 else 0) + 1))).prod

/-- The honeycomb transfer operator of equation (2.35) in degree `L - 1`. -/
noncomputable def ChangShrockHoneycomb.transfer (L : ℕ) [NeZero L] :
    Module.End ChangShrockHoneycomb.Coeff (ChangShrockHoneycomb.Space L) :=
  (ChangShrockHoneycomb.vertical L * ChangShrockHoneycomb.horizontal L true) *
    (ChangShrockHoneycomb.vertical L * ChangShrockHoneycomb.horizontal L false)

/-- The honeycomb eigenvalue conjecture of Chang–Shrock, equation (5.21). -/
def wishpool_target_prop : Prop :=
  ∀ (L : ℕ) (hL : 2 ≤ L) (_hEven : Even L),
    letI : NeZero L := ⟨by omega⟩
    ∃ w : ChangShrockHoneycomb.Space L, w ≠ 0 ∧
      ChangShrockHoneycomb.transfer L w =
        (ChangShrockHoneycomb.v ^ (2 * (L - 1)) *
          (ChangShrockHoneycomb.v + ChangShrockHoneycomb.q) ^ 2) • w
