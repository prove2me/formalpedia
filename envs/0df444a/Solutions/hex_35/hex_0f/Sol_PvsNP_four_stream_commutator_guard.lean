-- Prove2me | solution 1 for PvsNP.four_stream_commutator_guard
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:45:42.523275+00:00
-- url     : https://prove2.me/submissions/88d934d3-da92-4423-a88b-fad4e720fc0e

import Mathlib

set_option autoImplicit false

namespace PvsNP.SynchronousGroupGuards

variable {G : Type*} [Group G]

def pick (g : G) (b : Bool) : G := if b then g else 1

theorem Boolean_commutator_guard (g h : G) (noncommute : ¬ Commute g h) (a b : Bool) :
    pick g a * pick h b * (pick g a)⁻¹ * (pick h b)⁻¹ = 1 ↔
      ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> simp [pick, ← commutatorElement_def,
    commutatorElement_eq_one_iff_commute, noncommute]

/-- A cut between consecutive factors sees an equality of their products. -/
theorem contiguous_product_cut_rectangular {L R : Type*} (left : L → G) (right : R → G)
    (a a' : L) (b b' : R)
    (ab : left a * right b = 1) (ab' : left a * right b' = 1)
    (a'b : left a' * right b = 1) : left a' * right b' = 1 := by
  have same : left a' = left a := mul_right_cancel (a'b.trans ab.symm)
  simpa only [same] using ab'

/-- The graph of a three-letter group product is rectangular under every
nontrivial split because two coordinates determine the third. -/
theorem ternary_product_all_cuts (a a' b b' c c' : G) :
    ((a * b = c) → (a * b' = c') → (a' * b = c) → a' * b' = c') ∧
    ((a * b = c) → (a' * b = c') → (a * b' = c) → a' * b' = c') ∧
    ((a * b = c) → (a' * b' = c) → (a * b = c') → a' * b' = c') := by
  refine ⟨?_, ?_, ?_⟩
  · intro ab ab' a'b
    have same : a' = a := mul_right_cancel (a'b.trans ab.symm)
    simpa only [same] using ab'
  · intro ab a'b ab'
    have same : b' = b := mul_left_cancel (ab'.trans ab.symm)
    simpa only [same] using a'b
  · intro ab ab' abAlt
    exact ab'.trans (ab.symm.trans abAlt)

/-- An exact additive coding of the graph into any abelian group would
force the original group to be abelian. -/
theorem ternary_additive_encoding_forces_commute {A : Type*} [AddCommGroup A]
    (f g h : G → A) (labels : ∀ x y z : G, x * y = z ↔ f x + g y = h z) :
    ∀ x y : G, Commute x y := by
  have prod_label (x y : G) : h (x * y) = f x + g y := ((labels x y (x * y)).mp rfl).symm
  have injective : Function.Injective h := by
    intro x y same
    have exact := (labels x 1 y).mpr ((prod_label x 1).symm.trans (by simpa only [mul_one] using same))
    simpa using exact
  have left_relation (x : G) : h x = f x + g 1 := by
    simpa only [mul_one] using prod_label x 1
  have right_relation (x : G) : h x = f 1 + g x := by
    simpa only [one_mul] using prod_label 1 x
  intro x y
  apply injective
  rw [prod_label, prod_label,
    show f x = h x - g 1 by rw [left_relation]; abel,
    show f y = h y - g 1 by rw [left_relation]; abel,
    show g x = h x - f 1 by rw [right_relation]; abel,
    show g y = h y - f 1 by rw [right_relation]; abel]
  abel

end PvsNP.SynchronousGroupGuards

theorem solution {G : Type} [Group G] (g h : G) (noncommute : ¬ Commute g h) (a b : Bool) :
    let u := if a then g else 1
    let v := if b then h else 1
    u * v * u⁻¹ * v⁻¹ = 1 ↔ ¬ (a = true ∧ b = true) := by
  exact PvsNP.SynchronousGroupGuards.Boolean_commutator_guard g h noncommute a b
