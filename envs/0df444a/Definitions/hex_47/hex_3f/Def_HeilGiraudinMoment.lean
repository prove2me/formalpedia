-- Prove2me | Definitions.hex_47.hex_3f.Def_HeilGiraudinMoment
-- name    : HeilGiraudinMoment
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T14:52:04.382147+00:00
-- url     : https://prove2.me/theorems/473f8b92-eec1-5467-91a2-6d2ea78bfe8d
-- title:
--   Heilbronn Giraudin module GiraudinMoment
-- statement:
--   Module `GiraudinMoment` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinMoment.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Mathlib

/-!
Finite expectation bookkeeping for the Giraudin two-prime divisor moment.
This isolates the summation step from the arithmetic valuation bounds.
-/
namespace Heilbronn.Giraudin.Moment

open Finset
attribute [local instance] Classical.propDecidable

/-- Subtype cardinalities do not depend on the chosen decidability procedure. -/
theorem subtype_card_eq_of_decidable {α : Type*} [Fintype α]
    (P : α → Prop) (d₁ d₂ : DecidablePred P) :
    @Fintype.card {a // P a} (@Subtype.fintype α P d₁ ‹Fintype α›) =
      @Fintype.card {a // P a} (@Subtype.fintype α P d₂ ‹Fintype α›) := by
  have hd : d₁ = d₂ := by
    funext a
    exact Subsingleton.elim _ _
  subst d₂
  rfl

set_option linter.style.haveILetI false in
/-- The uniform weighted mass of a decidable finite event is its cardinality
multiplied by the per-outcome weight. -/
theorem sum_univ_indicator_eq_card_mul {Ω : Type*} [Fintype Ω]
    (Event : Ω → Prop) [DecidablePred Event] (weight : ℝ) :
    (∑ ω ∈ Finset.univ, if Event ω then weight else 0) =
      (Fintype.card {ω // Event ω} : ℝ) * weight := by
  classical
  rw [← Finset.sum_filter]
  have hcard : (Finset.univ.filter Event).card = Fintype.card {ω // Event ω} := by
    let e : {ω // Event ω} ≃ {ω // ω ∈ Finset.univ.filter Event} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun ω => by simp)
    letI : Fintype {ω // ω ∈ Finset.univ.filter Event} :=
      Finset.Subtype.fintype (Finset.univ.filter Event)
    calc
      #(Finset.univ.filter Event) =
          Fintype.card {ω // ω ∈ Finset.univ.filter Event} :=
        (Fintype.card_coe _).symm
      _ = Fintype.card {ω // Event ω} := Fintype.card_congr e.symm
  rw [Finset.sum_const, hcard]
  simp [nsmul_eq_mul, mul_comm]

set_option linter.style.haveILetI false in
/-- Convert a rational cardinality-probability estimate into the matching
uniform real weighted-event estimate used by the divisor moment. -/
theorem sum_univ_indicator_le_of_card_probability
    {Ω : Type*} [Fintype Ω] (Event : Ω → Prop) [DecidablePred Event]
    (N : ℕ) (tail : ℚ)
    (hprob : (Fintype.card {ω // Event ω} : ℚ) / (N : ℚ) ≤ tail) :
    (∑ ω ∈ Finset.univ,
      if Event ω then 1 / (N : ℝ) else 0) ≤ (tail : ℝ) := by
  have hprobR :
      (((Fintype.card {ω // Event ω} : ℚ) / (N : ℚ) : ℚ) : ℝ) ≤ (tail : ℝ) :=
    (Rat.cast_le).2 hprob
  rw [sum_univ_indicator_eq_card_mul]
  have hprobR' :
      (Fintype.card {ω // Event ω} : ℝ) / (N : ℝ) ≤ (tail : ℝ) := by
    simpa [Rat.cast_div] using hprobR
  simpa [div_eq_mul_inv] using hprobR'

/-- A pointwise upper bound on every joint tail event can be summed against
nonnegative costs to bound the expected finite two-parameter tail sum. -/
theorem weighted_joint_tail_sum_le {Ω ι κ : Type*}
    (outcomes : Finset Ω) (J : Finset ι) (K : Finset κ)
    (weight : Ω → ℝ) (event : ι → κ → Ω → Bool)
    (cost : ι → κ → ℝ) (tail : ι → κ → ℝ)
    (hcost : ∀ i ∈ J, ∀ j ∈ K, 0 ≤ cost i j)
    (htail : ∀ i ∈ J, ∀ j ∈ K,
      (∑ ω ∈ outcomes, if event i j ω = true then weight ω else 0) ≤ tail i j) :
    (∑ ω ∈ outcomes, weight ω *
      (∑ i ∈ J, ∑ j ∈ K,
        if event i j ω = true then cost i j else 0)) ≤
      ∑ i ∈ J, ∑ j ∈ K, cost i j * tail i j := by
  classical
  have hfactor :
      (∑ ω ∈ outcomes, weight ω *
        (∑ i ∈ J, ∑ j ∈ K,
          if event i j ω = true then cost i j else 0)) =
      ∑ ω ∈ outcomes, ∑ i ∈ J, ∑ j ∈ K,
        if event i j ω = true then weight ω * cost i j else 0 := by
    apply sum_congr rfl
    intro ω hω
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases he : event i j ω <;> simp [he]
  rw [hfactor, Finset.sum_comm (s := outcomes) (t := J)]
  simp_rw [Finset.sum_comm (s := outcomes) (t := K)]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have hevent :
      (∑ ω ∈ outcomes, if event i j ω = true then weight ω else 0) ≤ tail i j :=
    htail i hi j hj
  have hcost' := hcost i hi j hj
  calc
    (∑ ω ∈ outcomes, if event i j ω = true then weight ω * cost i j else 0) =
        (∑ ω ∈ outcomes, if event i j ω = true then weight ω else 0) * cost i j := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro ω hω
      by_cases he : event i j ω <;> simp [he]
    _ ≤ tail i j * cost i j := mul_le_mul_of_nonneg_right hevent hcost'
    _ = cost i j * tail i j := mul_comm _ _

/-- The product of two truncated geometric divisor sums expands as the
joint tail sum over both valuation levels. -/
theorem truncated_geometric_product_eq_joint_sum
    (a b k l Q R : ℕ) :
    (∑ i ∈ Finset.range k, if i ≤ a then (Q : ℝ)^i else 0) *
      (∑ j ∈ Finset.range l, if j ≤ b then (R : ℝ)^j else 0) =
    ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
      if i ≤ a ∧ j ≤ b then (Q : ℝ)^i * (R : ℝ)^j else 0 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hai : i ≤ a <;> by_cases hbj : j ≤ b <;> simp [hai, hbj]

/-- Truncated joint divisor moment of two valuation functions. At a sample,
its `(i,j)` summand is present exactly when both valuations reach those
levels. -/
noncomputable def truncatedJointDivisorMoment {Ω : Type*} (outcomes : Finset Ω)
    (weight : Ω → ℝ) (a b : Ω → ℕ) (k l : ℕ) (Q R : ℕ) : ℝ :=
  ∑ ω ∈ outcomes, weight ω *
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
      if (decide (i ≤ a ω) && decide (j ≤ b ω)) = true then
        (Q : ℝ)^i * (R : ℝ)^j else 0)

/-- Equivalent product form of the truncated joint divisor moment. This is
useful when comparing the valuation sum with the usual product definition of
a truncated divisor function. -/
theorem truncated_joint_divisor_moment_eq_sum_products {Ω : Type*}
    (outcomes : Finset Ω) (weight : Ω → ℝ) (a b : Ω → ℕ)
    (k l Q R : ℕ) :
    truncatedJointDivisorMoment outcomes weight a b k l Q R =
      ∑ ω ∈ outcomes, weight ω *
        ((∑ i ∈ Finset.range k, if i ≤ a ω then (Q : ℝ)^i else 0) *
         (∑ j ∈ Finset.range l, if j ≤ b ω then (R : ℝ)^j else 0)) := by
  classical
  unfold truncatedJointDivisorMoment
  apply Finset.sum_congr rfl
  intro ω hω
  rw [truncated_geometric_product_eq_joint_sum]
  simp only [decide_eq_true_eq, Bool.and_eq_true]

/-- The valuation-defined truncated moment is bounded by any uniform joint
Boolean-tail majorant. Boolean events keep the indicator independent of Lean's
choice of a `Decidable` instance for the equivalent proposition. -/
theorem truncated_joint_divisor_moment_le {Ω : Type*}
    (outcomes : Finset Ω) (weight : Ω → ℝ) (a b : Ω → ℕ)
    (k l Q R : ℕ) (tail : ℕ → ℕ → ℝ)
    (htail : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range l,
      (∑ ω ∈ outcomes,
        if (decide (i ≤ a ω) && decide (j ≤ b ω)) = true then weight ω else 0)
        ≤ tail i j) :
    truncatedJointDivisorMoment outcomes weight a b k l Q R ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
        ((Q : ℝ)^i * (R : ℝ)^j) * tail i j := by
  classical
  unfold truncatedJointDivisorMoment
  apply weighted_joint_tail_sum_le outcomes (Finset.range k) (Finset.range l)
    weight (fun i j ω => decide (i ≤ a ω) && decide (j ≤ b ω))
    (fun i j => (Q : ℝ)^i * (R : ℝ)^j) tail
  · intro i hi j hj
    positivity
  · exact htail

/-- Proposition-valued version of the joint-tail interface, for callers whose
probability estimates are naturally stated using inequalities. -/
theorem truncated_joint_divisor_moment_le_of_prop_tail {Ω : Type*}
    (outcomes : Finset Ω) (weight : Ω → ℝ) (a b : Ω → ℕ)
    (k l Q R : ℕ) (tail : ℕ → ℕ → ℝ)
    (htail : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range l,
      (∑ ω ∈ outcomes,
        if i ≤ a ω ∧ j ≤ b ω then weight ω else 0) ≤ tail i j) :
    truncatedJointDivisorMoment outcomes weight a b k l Q R ≤
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
        ((Q : ℝ)^i * (R : ℝ)^j) * tail i j := by
  apply truncated_joint_divisor_moment_le
  intro i hi j hj
  simpa [Bool.and_eq_true, decide_eq_true_eq] using htail i hi j hj

end Heilbronn.Giraudin.Moment

#print axioms Heilbronn.Giraudin.Moment.sum_univ_indicator_eq_card_mul
#print axioms Heilbronn.Giraudin.Moment.sum_univ_indicator_le_of_card_probability
#print axioms Heilbronn.Giraudin.Moment.weighted_joint_tail_sum_le
#print axioms Heilbronn.Giraudin.Moment.truncated_geometric_product_eq_joint_sum
#print axioms Heilbronn.Giraudin.Moment.truncated_joint_divisor_moment_eq_sum_products
#print axioms Heilbronn.Giraudin.Moment.truncated_joint_divisor_moment_le
#print axioms Heilbronn.Giraudin.Moment.truncated_joint_divisor_moment_le_of_prop_tail


