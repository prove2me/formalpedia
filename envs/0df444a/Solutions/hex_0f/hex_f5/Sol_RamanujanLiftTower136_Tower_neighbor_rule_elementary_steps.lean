-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.neighbor_rule_elementary_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:48:47.487498+00:00
-- url     : https://prove2.me/submissions/4c46ae40-e05c-4dab-a5fe-bc9233a9ec4a

import Mathlib

namespace RLT136NR

/-- There are `p + 1` lines in `𝔽_p²`. -/
theorem lines_count (p : ℕ) [Fact p.Prime] :
    Nat.card (Projectivization (ZMod p) (Fin 2 → ZMod p)) = p + 1 := by
  rw [Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p) (by simp)]
  simp

theorem odd_unit (n : ℕ) (z : ZMod (2 ^ n)) : IsUnit (1 + 2 * z) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨n, ?_⟩
  rw [mul_pow]
  have : (2 : ZMod (2 ^ n)) ^ n = 0 := by
    have := ZMod.natCast_self (2 ^ n); push_cast at this; exact this
  rw [this, zero_mul]

theorem odd_int_unit (n : ℕ) (k : ℤ) (z : ZMod (2 ^ n)) (hk : Odd k) :
    IsUnit ((k : ZMod (2 ^ n)) + 2 * z) := by
  obtain ⟨m, rfl⟩ := hk
  have := odd_unit n ((m : ZMod (2 ^ n)) + z)
  convert this using 1; push_cast; ring

/-- The neighbor rule `t ↦ (a t + b/2)(2 c t + e)⁻¹` is a permutation of `ℤ/2ⁿ` when `a, e` are odd
(with `β = b/2`). -/
theorem neighbor_bijective (n : ℕ) (a β c e : ℤ) (ha : Odd a) (he : Odd e) :
    Function.Bijective (fun t : ZMod (2 ^ n) =>
      ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * t + e)⁻¹) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  rw [← Finite.injective_iff_bijective]
  intro t u htu
  simp only at htu
  have hv : ∀ s : ZMod (2 ^ n), IsUnit ((2 : ZMod (2 ^ n)) * c * s + e) := by
    intro s
    have := odd_int_unit n e (c * s) he
    convert this using 1; ring
  have hdet : IsUnit ((a : ZMod (2 ^ n)) * e - 2 * β * c) := by
    have hae : Odd (a * e) := ha.mul he
    have := odd_int_unit n (a * e) (-(β * c)) hae
    convert this using 1; push_cast; ring
  obtain ⟨v, hv'⟩ := hv t
  obtain ⟨w, hw'⟩ := hv u
  have key : ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * u + e) =
      ((a : ZMod (2 ^ n)) * u + β) * ((2 : ZMod (2 ^ n)) * c * t + e) := by
    have h1 := ZMod.mul_inv_of_unit _ (hv t)
    have h2 := ZMod.mul_inv_of_unit _ (hv u)
    calc ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * u + e)
        = ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * t + e)⁻¹ *
            (((2 : ZMod (2 ^ n)) * c * t + e) * ((2 : ZMod (2 ^ n)) * c * u + e)) := by
          rw [show ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * t + e)⁻¹ *
            (((2 : ZMod (2 ^ n)) * c * t + e) * ((2 : ZMod (2 ^ n)) * c * u + e)) =
            ((a : ZMod (2 ^ n)) * t + β) * (((2 : ZMod (2 ^ n)) * c * t + e) *
              ((2 : ZMod (2 ^ n)) * c * t + e)⁻¹) * ((2 : ZMod (2 ^ n)) * c * u + e) by ring, h1]
          ring
      _ = ((a : ZMod (2 ^ n)) * u + β) * ((2 : ZMod (2 ^ n)) * c * u + e)⁻¹ *
            (((2 : ZMod (2 ^ n)) * c * t + e) * ((2 : ZMod (2 ^ n)) * c * u + e)) := by rw [htu]
      _ = ((a : ZMod (2 ^ n)) * u + β) * ((2 : ZMod (2 ^ n)) * c * t + e) := by
          rw [show ((a : ZMod (2 ^ n)) * u + β) * ((2 : ZMod (2 ^ n)) * c * u + e)⁻¹ *
            (((2 : ZMod (2 ^ n)) * c * t + e) * ((2 : ZMod (2 ^ n)) * c * u + e)) =
            ((a : ZMod (2 ^ n)) * u + β) * (((2 : ZMod (2 ^ n)) * c * u + e) *
              ((2 : ZMod (2 ^ n)) * c * u + e)⁻¹) * ((2 : ZMod (2 ^ n)) * c * t + e) by ring, h2]
          ring
  have h0 : ((a : ZMod (2 ^ n)) * e - 2 * β * c) * (t - u) = 0 := by
    linear_combination key
  have := (hdet.mul_right_eq_zero).mp h0
  exact sub_eq_zero.mp this

/-- The matrix identity `g (2t, 1)ᵀ = (2ct + e) (2 f(t), 1)ᵀ` with `b = 2β`. -/
theorem matrix_action {R : Type} [CommRing R] (a β c e t v : R) (hv : v * (2 * c * t + e) = 1) :
    2 * a * t + 2 * β = (2 * c * t + e) * (2 * ((a * t + β) * v)) ∧
    2 * c * t + e = (2 * c * t + e) * 1 := by
  constructor
  · linear_combination (-(2 * (a * t + β))) * hv
  · ring

end RLT136NR

theorem solution :
    (∀ (p : ℕ) [Fact p.Prime], Nat.card (Projectivization (ZMod p) (Fin 2 → ZMod p)) = p + 1) ∧
    (∀ (n : ℕ) (a β c e : ℤ), Odd a → Odd e →
      Function.Bijective (fun t : ZMod (2 ^ n) =>
        ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * t + e)⁻¹)) ∧
    (∀ (R : Type) [CommRing R] (a β c e t v : R), v * (2 * c * t + e) = 1 →
      2 * a * t + 2 * β = (2 * c * t + e) * (2 * ((a * t + β) * v))) :=
  ⟨fun p _ => RLT136NR.lines_count p, RLT136NR.neighbor_bijective,
   fun _ _ a β c e t v hv => (RLT136NR.matrix_action a β c e t v hv).1⟩
