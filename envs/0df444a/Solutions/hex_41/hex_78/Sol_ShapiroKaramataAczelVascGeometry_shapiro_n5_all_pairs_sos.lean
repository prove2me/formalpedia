-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.shapiro_n5_all_pairs_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:14:48.759698+00:00
-- url     : https://prove2.me/submissions/ddfd1264-ef4d-47cd-86b2-a4ae14eb97be

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x₁ x₂ x₃ x₄ x₅ : Int) :
    let S := x₁ + x₂ + x₃ + x₄ + x₅;
    let Q := x₁ * (x₂ + x₃) + x₂ * (x₃ + x₄) + x₃ * (x₄ + x₅) + x₄ * (x₅ + x₁) + x₅ * (x₁ + x₂);
    let pairs := (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2;
    4 * S ^ 2 - 10 * Q = pairs ∧
    10 * Q ≤ 4 * S ^ 2 ∧
    (4 * S ^ 2 = 10 * Q ↔ x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ ∧ x₄ = x₅) := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  intro S Q pairs
  have i1 : 4 * S ^ 2 - 10 * Q = pairs := by grind
  have h1 := sq (x₁ - x₂)
  have h2 := sq (x₁ - x₃)
  have h3 := sq (x₁ - x₄)
  have h4 := sq (x₁ - x₅)
  have h5 := sq (x₂ - x₃)
  have h6 := sq (x₂ - x₄)
  have h7 := sq (x₂ - x₅)
  have h8 := sq (x₃ - x₄)
  have h9 := sq (x₃ - x₅)
  have h10 := sq (x₄ - x₅)
  have hp : pairs = (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2 := rfl
  refine ⟨i1, by omega, ⟨fun h => ?_, fun ⟨e1, e2, e3, e4⟩ => by subst e1; subst e2; subst e3; subst e4; grind⟩⟩
  have q1 := sqz _ (by omega : (x₁ - x₂) ^ 2 = 0)
  have q2 := sqz _ (by omega : (x₂ - x₃) ^ 2 = 0)
  have q3 := sqz _ (by omega : (x₃ - x₄) ^ 2 = 0)
  have q4 := sqz _ (by omega : (x₄ - x₅) ^ 2 = 0)
  omega
