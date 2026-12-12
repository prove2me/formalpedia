-- Prove2me | Definitions.hex_7a.hex_3d.Def_HeilInterpolation
-- name    : HeilInterpolation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:28:04.739472+00:00
-- url     : https://prove2.me/theorems/7a3df21f-a179-5455-8cc6-1903d4e7b1e3
-- title:
--   Heilbronn Giraudin module Interpolation
-- statement:
--   Module `Interpolation` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/Interpolation.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_2f.hex_13.Def_HeilHeilbronnStatement

namespace Heilbronn.Interpolation

open OAI.Problem355 BigOSpeedrun.HeilbronnTriangle

noncomputable section

/-- The interval interpolation required by `Bound`: preserve the area guarantee when
passing from a comparable construction size to an arbitrary requested size. -/
theorem from_comparable_sizes (η : ℚ) (hη : (η : ℝ) ≤ 2)
    (a C : ℝ) (ha : 0 < a) (hC : 0 < C) (N : ℕ)
    (family : ∀ n : ℕ, N ≤ n → 1 ≤ n →
      ∃ P : Finset Point, n ≤ P.card ∧ (P.card : ℝ) ≤ C * (n : ℝ) ∧
        pointsInUnitSquare P ∧
        triangleAreasAtLeast P (a * (P.card : ℝ) ^ (-2 + (η : ℝ)))) : Bound η := by
  classical
  let e : ℝ := -2 + (η : ℝ)
  have he : e ≤ 0 := by dsimp [e]; linarith
  refine ⟨a * C ^ e, mul_pos ha (Real.rpow_pos_of_pos hC _), max N 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨P, hcard, hupper, hsq, harea⟩ := family n (le_trans (le_max_left _ _) hn) hn1
  obtain ⟨Q, hsub, hQ⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨Q, hQ, fun p hp => hsq p (hsub hp), ?_⟩
  have hPnat : 0 < P.card := by omega
  have hP : (0 : ℝ) < P.card := by exact_mod_cast hPnat
  have hpow : (C * (n : ℝ)) ^ e ≤ (P.card : ℝ) ^ e :=
    Real.rpow_le_rpow_of_nonpos hP hupper he
  intro p hp q hq r hr hpq hpr hqr
  calc
    a * C ^ e * (n : ℝ) ^ e = a * (C * (n : ℝ)) ^ e := by
      rw [Real.mul_rpow hC.le (Nat.cast_nonneg n), mul_assoc]
    _ ≤ a * (P.card : ℝ) ^ e := mul_le_mul_of_nonneg_left hpow ha.le
    _ ≤ triangleArea p q r := harea p (hsub hp) q (hsub hq) r (hsub hr) hpq hpr hqr

/-- Bertrand interpolation of §6.4. Here `R` and the size and area constants may
be arbitrarily large or small, as appropriate: no effective threshold is assumed. -/
theorem from_prime_family (η : ℚ) (hη : (η : ℝ) ≤ 2)
    (α a b d : ℝ) (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (R : ℕ) (family : ∀ r : ℕ, R ≤ r → Nat.Prime r →
      ∃ P : Finset Point, a * (r : ℝ) ^ α ≤ P.card ∧ (P.card : ℝ) ≤ b * (r : ℝ) ^ α ∧
        pointsInUnitSquare P ∧
        triangleAreasAtLeast P (d * (P.card : ℝ) ^ (-2 + (η : ℝ)))) : Bound η := by
  let C : ℝ := b * (2 : ℝ) ^ α / a
  let N : ℕ := ⌈a * ((R : ℝ) + 1) ^ α⌉₊
  apply from_comparable_sizes η hη d C hd (by dsimp [C]; positivity) N
  intro n hn _
  let y : ℝ := ((n : ℝ) / a) ^ (1 / α)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hyα : y ^ α = (n : ℝ) / a := by
    dsimp [y]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hny : a * y ^ α = (n : ℝ) := by
    rw [hyα, mul_div_cancel₀ _ ha.ne']
  have hR : (R : ℝ) + 1 ≤ y := by
    apply (Real.rpow_le_rpow_iff (by positivity) hy0 hα).1
    apply le_of_mul_le_mul_left _ ha
    rw [hny]
    have hnN : ⌈a * ((R : ℝ) + 1) ^ α⌉₊ ≤ n := by simpa [N] using hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnN)
  have hf : R + 1 ≤ ⌊y⌋₊ := by
    apply (Nat.le_floor_iff' (by omega)).2
    exact_mod_cast hR
  obtain ⟨r, hprime, hr, hrupper⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ (by omega)
  have hyr : y ≤ (r : ℝ) := (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hr)
  have hry : (r : ℝ) ≤ 2 * y := by
    calc
      (r : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) := by exact_mod_cast hrupper
      _ ≤ 2 * y := mul_le_mul_of_nonneg_left (Nat.floor_le hy0) (by norm_num)
  obtain ⟨P, hlow, hupp, hsq, harea⟩ := family r (by omega) hprime
  refine ⟨P, ?_, ?_, hsq, harea⟩
  · have h : (n : ℝ) ≤ P.card := by
      rw [← hny]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hyr hα.le) ha.le).trans hlow
    exact_mod_cast h
  · calc
      (P.card : ℝ) ≤ b * (r : ℝ) ^ α := hupp
      _ ≤ b * (2 * y) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hry hα.le) hb.le
      _ = C * (n : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy0, hyα]
        unfold C
        ring

/-- The size exponent for a sample-scale multiplier `r ^ γ`. -/
def giraudinAlpha (γ : ℝ) : ℝ := γ + 42 + 249 * (1260 - 1) - 9 * 419 - 9/2

/-- The parameter exponents simplify to the exact sample-size growth exponent. -/
theorem giraudinAlpha_eq (γ : ℝ) : giraudinAlpha γ = γ + 619515/2 := by
  unfold giraudinAlpha
  ring

#print axioms giraudinAlpha_eq

/-- Convert the squared-area bound in terms of the prime parameter to the
power-law area bound in terms of the constructed set's cardinality. -/
theorem giraudin_area_conversion (r m b α γ η : ℝ)
    (hr : 0 < r) (hm : 0 < m) (hb : 0 < b) (hη : 0 ≤ η)
    (hprod : α * η = 2 * γ) (hmupper : m ≤ b * r ^ α) :
    ((1 / b) ^ η / 64) * m ^ (-2 + η) ≤ r ^ (2 * γ) / (64 * m ^ 2) := by
  have hbase : m / b ≤ r ^ α := by
    rw [div_le_iff₀ hb]
    nlinarith
  have hpow : (m / b) ^ η ≤ r ^ (2 * γ) := by
    calc
      (m / b) ^ η ≤ (r ^ α) ^ η := Real.rpow_le_rpow (by positivity) hbase hη
      _ = r ^ (α * η) := by rw [← Real.rpow_mul hr.le]
      _ = r ^ (2 * γ) := by rw [hprod]
  have hfactor : (1 / b) ^ η * m ^ η = (m / b) ^ η := by
    rw [Real.div_rpow hm.le hb.le, Real.div_rpow (by norm_num) hb.le]
    simp
    field_simp
  calc
    ((1 / b) ^ η / 64) * m ^ (-2 + η) =
        ((1 / b) ^ η * m ^ η) / (64 * m ^ 2) := by
      rw [show (-2 : ℝ) + η = η - 2 by ring, Real.rpow_sub hm]
      field_simp
      norm_num [Real.rpow_natCast]
    _ = (m / b) ^ η / (64 * m ^ 2) := by rw [hfactor]
    _ ≤ r ^ (2 * γ) / (64 * m ^ 2) :=
      div_le_div_of_nonneg_right hpow (by positivity)

/-- If the construction supplies the uniformly sized prime-field family and
its squared-area estimate in terms of the prime parameter, the exact target
follows. -/
theorem bound_of_giraudin_prime_configurations
    (R : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {γ : ℝ} (hγ : 0 ≤ γ) (η : ℚ) (hη : 0 ≤ (η : ℝ))
    (hprod : giraudinAlpha γ * (η : ℝ) = 2 * γ)
    (family : ∀ r : ℕ, R ≤ r → Nat.Prime r →
      ∃ P : Finset Point,
        a * (r : ℝ) ^ giraudinAlpha γ ≤ P.card ∧
        (P.card : ℝ) ≤ b * (r : ℝ) ^ giraudinAlpha γ ∧
        pointsInUnitSquare P ∧
        triangleAreasAtLeast P
          ((r : ℝ) ^ (2 * γ) / (64 * (P.card : ℝ) ^ 2))) : Bound η := by
  have hα : 0 < giraudinAlpha γ := by rw [giraudinAlpha_eq]; linarith
  have hη₂ : (η : ℝ) ≤ 2 := by
    have hlt : 2 * γ < giraudinAlpha γ * 2 := by rw [giraudinAlpha_eq]; linarith
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h.le hα.le)) (hprod.trans_lt hlt)
  let d : ℝ := (1 / b) ^ (η : ℝ) / 64
  have hd : 0 < d := by dsimp [d]; positivity
  apply from_prime_family η hη₂ (giraudinAlpha γ) a b d hα ha hb hd R
  intro r hr hp
  obtain ⟨P, hlow, hupp, hsq, harea⟩ := family r hr hp
  refine ⟨P, hlow, hupp, hsq, ?_⟩
  have hrpos : (0 : ℝ) < r := by
    have := hp.two_le
    exact_mod_cast (show 0 < r by omega)
  have hmpos : (0 : ℝ) < P.card := by
    exact lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hrpos _)) hlow
  have hconvert := giraudin_area_conversion (r : ℝ) (P.card : ℝ) b
    (giraudinAlpha γ) γ (η : ℝ) hrpos hmpos hb hη hprod hupp
  have hconvert' : d * (P.card : ℝ) ^ (-2 + (η : ℝ)) ≤
      (r : ℝ) ^ (2 * γ) / (64 * (P.card : ℝ) ^ 2) := hconvert
  intro p hp' q hq r' hr' hpq hpr hqr
  exact (hconvert'.trans (harea p hp' q hq r' hr' hpq hpr hqr))

#print axioms Heilbronn.Interpolation.giraudin_area_conversion
#print axioms Heilbronn.Interpolation.bound_of_giraudin_prime_configurations

/-- Exact arithmetic for §6.3 of the composite-modulus preprint. -/
theorem giraudin_exponent :
    let γ : ℚ := 619515 / 619517
    let α : ℚ := γ + 42 + 249 * (1260 - 1) - 9 * 419 - 9/2
    2 * γ / α = 4 / 619519 ∧ (2 : ℚ) / 100866719 < 2 * γ / α := by
  norm_num

/-- The Chen record constant is the stated rational, without rounding. -/
theorem chen_exponent :
    let ρ : ℚ := 249 * 408781 + 3 - 9 * 102195
    let γ : ℚ := ρ / (ρ + 1)
    2 * γ / (ρ + γ) = 2 / 100866719 := by
  norm_num

end

end Heilbronn.Interpolation

#print axioms Heilbronn.Interpolation.from_comparable_sizes
#print axioms Heilbronn.Interpolation.from_prime_family


