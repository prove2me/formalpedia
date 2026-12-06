-- Prove2me | solution 1 for PvsNP.sparse_table_fiber_constancy_by_one_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:54:56.911829+00:00
-- url     : https://prove2.me/submissions/7b73b1d2-f046-40d3-b70a-350d2426b330

import Mathlib

set_option autoImplicit false

namespace PvsNP.SparseQuotientTable

/-- Given the first explicit row at each key where a row is present, testing
the grouped explicit rows and counting nondefault fibers is exact. -/
theorem sparse_check_iff {Key Class Effect : Type*} [DecidableEq Key] [DecidableEq Class]
    (domain present : Finset Key) (coarsen : Key → Class)
    (declared : Key → Effect) (abstract : Class → Effect) (fallback : Effect) :
    (∀ k ∈ domain, (if k ∈ present then declared k else fallback) = abstract (coarsen k)) ↔
      (∀ k ∈ domain, k ∈ present → declared k = abstract (coarsen k)) ∧
      (∀ cls, abstract cls ≠ fallback →
        ((domain.filter (fun k => coarsen k = cls)).filter (· ∈ present)).card =
          (domain.filter (fun k => coarsen k = cls)).card) := by
  constructor
  · intro exact
    constructor
    · intro k hk used
      simpa only [if_pos used] using exact k hk
    · intro cls defined
      congr 1
      apply Finset.filter_eq_self.mpr
      intro k hk
      obtain ⟨inside, sameClass⟩ := Finset.mem_filter.mp hk
      by_contra unused
      have row := exact k inside
      rw [if_neg unused, sameClass] at row
      exact defined row.symm
  · rintro ⟨explicit, filled⟩ k inside
    by_cases used : k ∈ present
    · simpa only [if_pos used] using explicit k inside used
    · rw [if_neg used, eq_comm]
      by_contra defined
      have atClass : k ∈ domain.filter (fun a => coarsen a = coarsen k) :=
        Finset.mem_filter.mpr ⟨inside, rfl⟩
      have same : (domain.filter (fun a => coarsen a = coarsen k)).filter (· ∈ present) =
          domain.filter (fun a => coarsen a = coarsen k) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (filled _ defined).ge
      have inFiltered : k ∈ (domain.filter (fun a => coarsen a = coarsen k)).filter (· ∈ present) := by
        rw [same]
        exact atClass
      exact used (Finset.mem_filter.mp inFiltered).2

/-- When the allowed concrete keys are a product of independent coordinate
domains, the fiber sizes are products of the sizes of the coordinate fibers. -/
theorem product_fiber_card {Coordinate : Type*} [Fintype Coordinate]
    {Local Label : Coordinate → Type*}
    (project : (i : Coordinate) → Local i → Label i) (target : (i : Coordinate) → Label i) :
    Nat.card {x : (i : Coordinate) → Local i // ∀ i, project i (x i) = target i} =
      ∏ i, Nat.card {x : Local i // project i x = target i} := by
  classical
  let unpack : {x : (i : Coordinate) → Local i // ∀ i, project i (x i) = target i} ≃
      ((i : Coordinate) → {x : Local i // project i x = target i}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun x => Subtype.ext (by funext i; rfl)
      right_inv := fun x => by funext i; rfl }
  exact (Nat.card_congr unpack).trans Nat.card_pi

/-- On a product domain, a projected transition is constant on a fiber
exactly when changing a single coordinate within its class cannot alter it.
For a sparse table, testing that rule only on contexts with at least one
explicit row is enough. -/
theorem fiber_constant_iff_sparse_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    {Local Label : I → Type*} {Effect : Type*}
    (allowed : (i : I) → Local i → Prop) (project : (i : I) → Local i → Label i)
    (table : ((i : I) → Local i) → Option Effect) (fallback : Effect) :
    (∀ x y, (∀ i, allowed i (x i)) → (∀ i, allowed i (y i)) →
      (∀ i, project i (x i) = project i (y i)) →
      (table x).getD fallback = (table y).getD fallback) ↔
    (∀ (k : I) x y, (∀ i, allowed i (x i)) → (∀ i, allowed i (y i)) →
      (∀ i, i ≠ k → x i = y i) → project k (x k) = project k (y k) →
      (table x).isSome = true ∨ (table y).isSome = true →
      (table x).getD fallback = (table y).getD fallback) := by
  constructor
  · intro global k x y hx hy fixed atK _
    apply global x y hx hy
    intro i
    by_cases equal : i = k
    · subst i
      exact atK
    · rw [fixed i equal]
  · intro locally x y hx hy equivalent
    let mix := fun (used : Finset I) i => if i ∈ used then y i else x i
    have allowedMix (used : Finset I) (i : I) : allowed i (mix used i) := by
      by_cases h : i ∈ used
      · simpa [mix, h] using hy i
      · simpa [mix, h] using hx i
    have every (used : Finset I) : (table (mix used)).getD fallback = (table x).getD fallback := by
      induction used using Finset.induction_on with
      | empty => simp [mix]
      | @insert k used fresh ih =>
          refine Eq.trans ?_ ih
          by_cases present : (table (mix (insert k used))).isSome = true ∨
              (table (mix used)).isSome = true
          · refine locally k (mix (insert k used)) (mix used) (allowedMix _) (allowedMix _) ?_ ?_ present
            · intro i different
              simp [mix, different]
            · simpa [mix, fresh] using (equivalent k).symm
          · simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at present
            rw [Option.isNone_iff_eq_none.mp present.1, Option.isNone_iff_eq_none.mp present.2]
    simpa [mix] using (every Finset.univ).symm

end PvsNP.SparseQuotientTable

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    {Local Label : I → Type} {Effect : Type}
    (allowed : (i : I) → Local i → Prop) (project : (i : I) → Local i → Label i)
    (table : ((i : I) → Local i) → Option Effect) (fallback : Effect) :
    (∀ x y, (∀ i, allowed i (x i)) → (∀ i, allowed i (y i)) →
      (∀ i, project i (x i) = project i (y i)) →
      (table x).getD fallback = (table y).getD fallback) ↔
    (∀ (k : I) x y, (∀ i, allowed i (x i)) → (∀ i, allowed i (y i)) →
      (∀ i, i ≠ k → x i = y i) → project k (x k) = project k (y k) →
      (table x).isSome = true ∨ (table y).isSome = true →
      (table x).getD fallback = (table y).getD fallback) := by
  exact PvsNP.SparseQuotientTable.fiber_constant_iff_sparse_coordinates allowed project table fallback
