-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.lift_difference_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:30:56.141609+00:00
-- url     : https://prove2.me/submissions/d8ed6bed-8028-43f7-b25c-0f66216fb217

import Mathlib

namespace RLT136LD

/-- `x` is odd in `ZMod (2^k)`: `x = 1 + 2y`. -/
def IsOddZ {k : ℕ} (x : ZMod (2 ^ k)) : Prop := ∃ y, x = 1 + 2 * y

theorem oddZ_mul {k : ℕ} {x y : ZMod (2 ^ k)} (hx : IsOddZ x) (hy : IsOddZ y) : IsOddZ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b + 2 * a * b, by ring⟩

theorem oddZ_inv {k : ℕ} {x : ZMod (2 ^ k)} (hx : IsOddZ x) (hu : IsUnit x) : IsOddZ x⁻¹ := by
  obtain ⟨a, ha⟩ := hx
  have h := ZMod.mul_inv_of_unit x hu
  refine ⟨-(a * x⁻¹), ?_⟩
  rw [ha] at h ⊢
  linear_combination h

theorem oddZ_int {k : ℕ} (m : ℤ) (z : ZMod (2 ^ k)) (hm : Odd m) : IsOddZ ((m : ZMod (2 ^ k)) + 2 * z) := by
  obtain ⟨j, rfl⟩ := hm
  exact ⟨j + z, by push_cast; ring⟩

theorem oddZ_unit {k : ℕ} {x : ZMod (2 ^ k)} (hx : IsOddZ x) : IsUnit x := by
  obtain ⟨a, rfl⟩ := hx
  apply IsNilpotent.isUnit_one_add
  refine ⟨k, ?_⟩
  rw [mul_pow]
  have : (2 : ZMod (2 ^ k)) ^ k = 0 := by
    have := ZMod.natCast_self (2 ^ k); push_cast at this; exact this
  rw [this, zero_mul]

theorem pow_mul_odd (n : ℕ) {x : ZMod (2 ^ (n + 1))} (hx : IsOddZ x) : (2 : ZMod (2 ^ (n + 1))) ^ n * x = 2 ^ n := by
  obtain ⟨a, rfl⟩ := hx
  have : (2 : ZMod (2 ^ (n + 1))) ^ (n + 1) = 0 := by
    have := ZMod.natCast_self (2 ^ (n + 1)); push_cast at this; exact this
  linear_combination a * this

/-- Lemma 6.1 / Prop 6.2: `f(t + 2ⁿ) - f(t) ≡ 2ⁿ (mod 2ⁿ⁺¹)` for the neighbor rule
`f(t) = (a t + β)(2 c t + e)⁻¹` with `a, e` odd. -/
theorem lift_difference (n : ℕ) (a β c e : ℤ) (ha : Odd a) (he : Odd e) (t : ZMod (2 ^ (n + 1))) :
    let f := fun s : ZMod (2 ^ (n + 1)) =>
      ((a : ZMod (2 ^ (n + 1))) * s + β) * ((2 : ZMod (2 ^ (n + 1))) * c * s + e)⁻¹
    f (t + 2 ^ n) - f t = 2 ^ n := by
  intro f
  have hvo : IsOddZ ((2 : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) * t + (e : ZMod (2 ^ (n + 1)))) := by
    have := oddZ_int (k := n + 1) e (c * t) he; convert this using 1; ring
  have hwo : IsOddZ ((2 : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) * (t + 2 ^ n) + (e : ZMod (2 ^ (n + 1)))) := by
    have := oddZ_int (k := n + 1) e (c * (t + 2 ^ n)) he; convert this using 1; ring
  have hdo : IsOddZ ((a : ZMod (2 ^ (n + 1))) * (e : ZMod (2 ^ (n + 1))) -
      2 * (c : ZMod (2 ^ (n + 1))) * (β : ZMod (2 ^ (n + 1)))) := by
    have := oddZ_int (k := n + 1) (a * e) (-(c * β)) (ha.mul he); convert this using 1; push_cast; ring
  have hvu := oddZ_unit hvo
  have hwu := oddZ_unit hwo
  have hv1 := ZMod.mul_inv_of_unit _ hvu
  have hw1 := ZMod.mul_inv_of_unit _ hwu
  have key : f (t + 2 ^ n) - f t =
      2 ^ n * (((a : ZMod (2 ^ (n + 1))) * (e : ZMod (2 ^ (n + 1))) -
        2 * (c : ZMod (2 ^ (n + 1))) * (β : ZMod (2 ^ (n + 1)))) *
        (((2 : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) * t + (e : ZMod (2 ^ (n + 1))))⁻¹ * ((2 : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) * (t + 2 ^ n) + (e : ZMod (2 ^ (n + 1))))⁻¹)) := by
    simp only [f]
    generalize hV : ((2 : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) * t + (e : ZMod (2 ^ (n + 1)))) = v at hv1 ⊢
    generalize hW : ((2 : ZMod (2 ^ (n + 1))) * (c : ZMod (2 ^ (n + 1))) * (t + 2 ^ n) + (e : ZMod (2 ^ (n + 1)))) = w at hw1 ⊢
    linear_combination (-(((a : ZMod (2 ^ (n + 1))) * (t + 2 ^ n) + (β : ZMod (2 ^ (n + 1)))) * w⁻¹)) * hv1 +
      (((a : ZMod (2 ^ (n + 1))) * t + (β : ZMod (2 ^ (n + 1)))) * v⁻¹) * hw1 -
      (((a : ZMod (2 ^ (n + 1))) * (t + 2 ^ n) + (β : ZMod (2 ^ (n + 1)))) * v⁻¹ * w⁻¹) * hV +
      (((a : ZMod (2 ^ (n + 1))) * t + (β : ZMod (2 ^ (n + 1)))) * v⁻¹ * w⁻¹) * hW
  rw [key]
  exact pow_mul_odd n (oddZ_mul hdo (oddZ_mul (oddZ_inv hvo hvu) (oddZ_inv hwo hwu)))

/-- Parity of the generator matrices (4.2): scalar reduction mod 2 and odd determinant force odd
diagonal and even off-diagonal entries. -/
theorem generator_parity (a b c e : ℤ) (hb : Even b) (_hc : Even c) (hdet : Odd (a * e - b * c)) :
    Odd a ∧ Odd e := by
  have hbc : Even (b * c) := hb.mul_right c
  have hae : Odd (a * e) := by
    have : a * e = (a * e - b * c) + b * c := by ring
    rw [this]; exact hdet.add_even hbc
  exact Int.odd_mul.mp hae

end RLT136LD

theorem solution :
    (∀ (n : ℕ) (a β c e : ℤ), Odd a → Odd e → ∀ t : ZMod (2 ^ (n + 1)),
      (fun s : ZMod (2 ^ (n + 1)) =>
          ((a : ZMod (2 ^ (n + 1))) * s + β) * ((2 : ZMod (2 ^ (n + 1))) * c * s + e)⁻¹) (t + 2 ^ n) -
        (fun s : ZMod (2 ^ (n + 1)) =>
          ((a : ZMod (2 ^ (n + 1))) * s + β) * ((2 : ZMod (2 ^ (n + 1))) * c * s + e)⁻¹) t = 2 ^ n) ∧
    (∀ a b c e : ℤ, Even b → Even c → Odd (a * e - b * c) → Odd a ∧ Odd e) :=
  ⟨fun n a β c e ha he t => RLT136LD.lift_difference n a β c e ha he t,
    fun a b c e hb hc hd => RLT136LD.generator_parity a b c e hb hc hd⟩
