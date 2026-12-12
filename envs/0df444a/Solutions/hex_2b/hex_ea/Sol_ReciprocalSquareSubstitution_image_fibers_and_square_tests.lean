-- Prove2me | solution 1 for ReciprocalSquareSubstitution.image_fibers_and_square_tests
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T19:05:35.732463+00:00
-- url     : https://prove2.me/submissions/5e6bf350-cf1b-4c87-8206-5c25962137ed

import Mathlib

namespace ReciprocalSquareSubstitution

variable {K : Type*} [Field K]

private theorem add_one_ne_zero {h : K} (hh : h ≠ -1) : h + 1 ≠ 0 := by
  intro he
  apply hh
  linear_combination he

/-- The reciprocal parameter has square discriminant away from its pole. -/
private theorem discriminant_eq_square (h : K) (hh : h ≠ -1) :
    1 - 4 * (h / (h + 1) ^ 2) = ((1 - h) / (h + 1)) ^ 2 := by
  field_simp [add_one_ne_zero hh]
  ring

/-- Every square discriminant gives a finite lift. A square root equal to -1
can be replaced by its negative in characteristic different from two. -/
private theorem exists_lift_iff (h₂ : (2 : K) ≠ 0) (u : K) :
    (∃ h : K, h ≠ -1 ∧ u = h / (h + 1) ^ 2) ↔ IsSquare (1 - 4 * u) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨(1 - h) / (h + 1), by rw [← pow_two, discriminant_eq_square h hh]⟩
  · rintro ⟨z, hz⟩
    have hz' : z ^ 2 = 1 - 4 * u := by rw [pow_two, ← hz]
    have hw : ∃ w : K, w ≠ -1 ∧ w ^ 2 = 1 - 4 * u := by
      by_cases hneg : z = -1
      · refine ⟨-z, ?_, by simpa only [neg_sq] using hz'⟩
        rw [hneg, neg_neg]
        intro h
        apply h₂
        linear_combination h
      · exact ⟨z, hneg, hz'⟩
    obtain ⟨w, hw, hwsq⟩ := hw
    let h := (1 - w) / (w + 1)
    have hw₁ := add_one_ne_zero hw
    have hh₁ : h + 1 = 2 / (w + 1) := by
      dsimp [h]
      field_simp [hw₁]
      ring
    have hh₀ : h + 1 ≠ 0 := by rw [hh₁]; exact div_ne_zero h₂ hw₁
    refine ⟨h, fun he => hh₀ (by rw [he]; ring), ?_⟩
    rw [hh₁]
    dsimp [h]
    field_simp [hw₁, h₂]
    linear_combination hwsq

/-- The fibers remain exactly reciprocal pairs over an arbitrary field. -/
private theorem eq_parameter_iff (h k : K) (hh : h ≠ -1) (hk : k ≠ -1) :
    h / (h + 1) ^ 2 = k / (k + 1) ^ 2 ↔ h = k ∨ h * k = 1 := by
  rw [div_eq_div_iff (pow_ne_zero _ (add_one_ne_zero hh)) (pow_ne_zero _ (add_one_ne_zero hk))]
  have hfactor : h * (k + 1) ^ 2 - k * (h + 1) ^ 2 = (h - k) * (1 - h * k) := by ring
  rw [← sub_eq_zero, hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : K))]

/-- The zero parameter has a unique finite lift in the domain. -/
private theorem parameter_eq_zero_iff (h : K) (hh : h ≠ -1) :
    h / (h + 1) ^ 2 = 0 ↔ h = 0 := by
  rw [div_eq_zero_iff]
  exact or_iff_left (pow_ne_zero _ (add_one_ne_zero hh))

/-- Dividing a reciprocal quadratic by the square denominator gives
an affine linear expression in the reciprocal parameter. -/
private theorem normalize_quadratic (a h : K) (hh : h ≠ -1) :
    (h ^ 2 + a * h + 1) / (h + 1) ^ 2 =
      1 + (a - 2) * (h / (h + 1) ^ 2) := by
  field_simp [add_one_ne_zero hh]
  ring

/-- The normalization preserves being a square. -/
private theorem quadratic_square_iff (a h : K) (hh : h ≠ -1) :
    IsSquare (h ^ 2 + a * h + 1) ↔
      IsSquare (1 + (a - 2) * (h / (h + 1) ^ 2)) := by
  rw [← normalize_quadratic a h hh]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y / (h + 1), ?_⟩
    rw [hy, pow_two, div_mul_div_comm]
  · rintro ⟨v, hv⟩
    refine ⟨v * (h + 1), ?_⟩
    rw [(div_eq_iff (pow_ne_zero 2 (add_one_ne_zero hh))).mp hv]
    ring

/-- The image, finite fibers, and quadratic square tests for the reciprocal substitution. -/
private theorem image_fibers_and_square_tests (h₂ : (2 : K) ≠ 0) :
    (∀ u : K, (∃ h : K, h ≠ -1 ∧ u = h / (h + 1) ^ 2) ↔ IsSquare (1 - 4 * u)) ∧
    (∀ h k : K, h ≠ -1 → k ≠ -1 →
      (h / (h + 1) ^ 2 = k / (k + 1) ^ 2 ↔ h = k ∨ h * k = 1)) ∧
    (∀ a h : K, h ≠ -1 →
      (IsSquare (h ^ 2 + a * h + 1) ↔ IsSquare (1 + (a - 2) * (h / (h + 1) ^ 2)))) :=
  ⟨exists_lift_iff h₂, eq_parameter_iff, quadratic_square_iff⟩

end ReciprocalSquareSubstitution

theorem solution {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) :
    (∀ u : K, (∃ h : K, h ≠ -1 ∧ u = h / (h + 1) ^ 2) ↔ IsSquare (1 - 4 * u)) ∧
    (∀ h k : K, h ≠ -1 → k ≠ -1 →
      (h / (h + 1) ^ 2 = k / (k + 1) ^ 2 ↔ h = k ∨ h * k = 1)) ∧
    (∀ a h : K, h ≠ -1 →
      (IsSquare (h ^ 2 + a * h + 1) ↔ IsSquare (1 + (a - 2) * (h / (h + 1) ^ 2)))) :=
  ReciprocalSquareSubstitution.image_fibers_and_square_tests h₂
