-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinAlg_scale_cech
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:17:59.23624+00:00
-- url     : https://prove2.me/submissions/9563eed8-8b1e-4890-9c9c-d9c43b6fc670

import Definitions.hex_77.hex_f4.Def_HodgeComputerFPT_GysinAlg_Alt

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

section ScaleCechProof

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

section CharZeroProof
variable [CharZero K]

lemma scale_unit {f : Fin 6 → A} (L : Aˣ) (i : Fin 6) (ui : IsUnit (f i)) :
    IsUnit (scaleF L f i) :=
  (L.isUnit.pow (gysinWt i)).mul ui

private lemma L_inv_pow_mul (L : Aˣ) (n : ℕ) : (L⁻¹ : Aˣ).1 ^ n * L.1 ^ n = 1 := by
  rw [← mul_pow, Units.inv_mul, one_pow]

lemma rawA013_scale (L : Aˣ) (f : Fin 6 → A) (u0 u1 u3) :
    rawA013 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 1 u1) (scale_unit L 3 u3) =
      rawA013 (K := K) f u0 u1 u3 := by
  simp only [rawA013, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u0 L 2, isUnit_scale_inv u1 L 3]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  simp only [Nat.cast_ofNat] at hc0 hc1
  rw [hc0, hc1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h2 := L_inv_pow_mul L 2
  have h3 := L_inv_pow_mul L 3
  linear_combination (u0.unit⁻¹.1 * u1.unit⁻¹.1 * (L⁻¹ : Aˣ).1 ^ 3 * L.1 ^ 3) * h2 +
    (u0.unit⁻¹.1 * u1.unit⁻¹.1) * h3

lemma rawA023_scale (L : Aˣ) (f : Fin 6 → A) (u0 u2 u3) :
    rawA023 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 2 u2) (scale_unit L 3 u3) =
      rawA023 (K := K) f u0 u2 u3 := by
  simp only [rawA023, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u0 L 2, isUnit_scale_inv u2 L 2, isUnit_scale_inv u3 L 4]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  simp only [Nat.cast_ofNat] at hc0 hc1
  rw [hc0, hc1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h8 : (L⁻¹ : Aˣ).1 ^ 8 * L.1 ^ 8 = 1 := L_inv_pow_mul L 8
  linear_combination -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h8

lemma rawA123_scale (L : Aˣ) (f : Fin 6 → A) (u1 u2 u3) :
    rawA123 (K := K) (scaleF L f) (scale_unit L 1 u1) (scale_unit L 2 u2) (scale_unit L 3 u3) =
      rawA123 (K := K) f u1 u2 u3 := by
  simp only [rawA123, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u1 L 3, isUnit_scale_inv u2 L 2, isUnit_scale_inv u3 L 4]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  simp only [Nat.cast_ofNat] at hc0 hc1
  rw [hc0, hc1, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have h9 : (L⁻¹ : Aˣ).1 ^ 9 * L.1 ^ 9 = 1 := L_inv_pow_mul L 9
  linear_combination (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * h9

lemma rawA134_scale (L : Aˣ) (f : Fin 6 → A) (u1 u3 u4) :
    rawA134 (K := K) (scaleF L f) (scale_unit L 1 u1) (scale_unit L 3 u3) (scale_unit L 4 u4) =
      rawA134 (K := K) f u1 u3 u4 := by
  simp only [rawA134, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u1 L 3, isUnit_scale_inv u3 L 4]
  have hc1 := covDer_scale (K := K) (f 4) u4 3 (f 1) L
  have hc3 := covDer_scale (K := K) (f 4) u4 4 (f 3) L
  simp only [Nat.cast_ofNat] at hc1 hc3
  rw [hc1, hc3, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 2
  have h7 : (L⁻¹ : Aˣ).1 ^ 7 * L.1 ^ 7 = 1 := L_inv_pow_mul L 7
  linear_combination (u1.unit⁻¹.1 * u3.unit⁻¹.1) * h7

lemma rawA034_scale (L : Aˣ) (f : Fin 6 → A) (u0 u3 u4) :
    rawA034 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 3 u3) (scale_unit L 4 u4) =
      rawA034 (K := K) f u0 u3 u4 := by
  simp only [rawA034, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u0 L 2, isUnit_scale_inv u3 L 4, isUnit_scale_inv u4 L 4]
  have hc0 := covDer_scale (K := K) (f 4) u4 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 4) u4 3 (f 1) L
  have hc3 := covDer_scale (K := K) (f 4) u4 4 (f 3) L
  have hc5 := covDer_scale (K := K) (f 4) u4 3 (f 5) L
  simp only [Nat.cast_ofNat] at hc0 hc1 hc3 hc5
  rw [hc0, hc1, hc3, hc5]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  · congr 1
    · congr 2
      have h6 : (L⁻¹ : Aˣ).1 ^ 6 * L.1 ^ 6 = 1 := L_inv_pow_mul L 6
      linear_combination (u0.unit⁻¹.1 * u3.unit⁻¹.1) * h6
    · congr 1
      have h10 : (L⁻¹ : Aˣ).1 ^ 10 * L.1 ^ 10 = 1 := L_inv_pow_mul L 10
      linear_combination (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) * h10
  · congr 1
    have h6 : (L⁻¹ : Aˣ).1 ^ 6 * L.1 ^ 6 = 1 := L_inv_pow_mul L 6
    linear_combination (u0.unit⁻¹.1 * u4.unit⁻¹.1) * h6

lemma rawB23_scale (L : Aˣ) (f : Fin 6 → A) (u2 u3) :
    rawB23 (K := K) (scaleF L f) (scale_unit L 2 u2) (scale_unit L 3 u3) =
      rawB23 (K := K) f u2 u3 := by
  simp only [rawB23, scaleF, gysinWt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [isUnit_scale_inv u2 L 2, isUnit_scale_inv u3 L 4]
  have hc0 := covDer_scale (K := K) (f 3) u3 2 (f 0) L
  have hc1 := covDer_scale (K := K) (f 3) u3 3 (f 1) L
  have hc4 := covDer_scale (K := K) (f 3) u3 4 (f 4) L
  have hc5 := covDer_scale (K := K) (f 3) u3 3 (f 5) L
  simp only [Nat.cast_ofNat] at hc0 hc1 hc4 hc5
  rw [hc0, hc1, hc4, hc5]
  have hmid : (L.1 ^ 4 * f 4) • (L.1 ^ 3 • covDer (K := K) (f 3) u3 3 (f 5)) -
      (L.1 ^ 3 * f 5) • (L.1 ^ 4 • covDer (K := K) (f 3) u3 4 (f 4)) =
      L.1 ^ 7 • (f 4 • covDer (K := K) (f 3) u3 3 (f 5) - f 5 • covDer (K := K) (f 3) u3 4 (f 4)) := by
    rw [smul_smul, smul_smul, smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hmid]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have h12 : (L⁻¹ : Aˣ).1 ^ 12 * L.1 ^ 12 = 1 := L_inv_pow_mul L 12
  linear_combination (u2.unit⁻¹.1 ^ 2 * u3.unit⁻¹.1 ^ 2) * h12

lemma rawA124_scale (L : Aˣ) (f : Fin 6 → A) (u1 u2 u4) :
    rawA124 (K := K) (scaleF L f) (scale_unit L 1 u1) (scale_unit L 2 u2) (scale_unit L 4 u4) =
      rawA124 (K := K) f u1 u2 u4 := by
  unfold rawA124
  have h := rawA013_scale (K := K) L (swapF f) u2 u1 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawA024_scale (L : Aˣ) (f : Fin 6 → A) (u0 u2 u4) :
    rawA024 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 2 u2) (scale_unit L 4 u4) =
      rawA024 (K := K) f u0 u2 u4 := by
  unfold rawA024
  have h := rawA023_scale (K := K) L (swapF f) u2 u0 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawA014_scale (L : Aˣ) (f : Fin 6 → A) (u0 u1 u4) :
    rawA014 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 1 u1) (scale_unit L 4 u4) =
      rawA014 (K := K) f u0 u1 u4 := by
  unfold rawA014
  have h := rawA123_scale (K := K) L (swapF f) u1 u0 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawA234_scale (L : Aˣ) (f : Fin 6 → A) (u2 u3 u4) :
    rawA234 (K := K) (scaleF L f) (scale_unit L 2 u2) (scale_unit L 3 u3) (scale_unit L 4 u4) =
      rawA234 (K := K) f u2 u3 u4 := by
  unfold rawA234
  have h := rawA034_scale (K := K) L (swapF f) u2 u4 u3
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using congrArg Neg.neg h

lemma rawB04_scale (L : Aˣ) (f : Fin 6 → A) (u0 u4) :
    rawB04 (K := K) (scaleF L f) (scale_unit L 0 u0) (scale_unit L 4 u4) =
      rawB04 (K := K) f u0 u4 := by
  unfold rawB04
  have h := rawB23_scale (K := K) L (swapF f) u0 u4
  have hsw : swapF (scaleF L f) = scaleF L (swapF f) := (scaleF_swap L f).symm
  simpa only [hsw] using h

lemma rawA134_swap (f : Fin 6 → A) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA134 (K := K) (swapF f) u1 u4 u3 = -rawA134 (K := K) f u1 u3 u4 := by
  simp only [rawA134, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 := covDer_change_ref (K := K) (f 3) (f 4) u3 u4 3 (f 1)
  have hc4 := covDer_change_ref (K := K) (f 3) (f 4) u3 u4 4 (f 4)
  rw [covDer_self, zero_sub] at hc4
  have h4 : ((4 : ℤ) : K) / 4 = 1 := by norm_num
  rw [h4, one_smul] at hc4
  rw [hc1, hc4, sub_mul, mul_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, covDer_mul_self, smul_zero, smul_zero, smul_zero, neg_zero, sub_zero,
      smul_neg, smul_neg, smul_smul]
  have hu4 : u4.unit⁻¹.1 * f 4 = 1 := isUnit_inv_mul u4
  have hcoeff : u1.unit⁻¹.1 * u4.unit⁻¹.1 * (f 4 * u3.unit⁻¹.1) = u1.unit⁻¹.1 * u3.unit⁻¹.1 := by
    linear_combination (u1.unit⁻¹.1 * u3.unit⁻¹.1) * hu4
  rw [hcoeff]

omit [CharZero K] in
/-- Čech equation (1/5): `(0, 1, 2, 3)`. -/
lemma cech_0123 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) :
    rawA123 (K := K) f u1 u2 u3 - rawA023 f u0 u2 u3 + rawA013 f u0 u1 u3 = 0 := by
  simp only [rawA123, rawA023, rawA013, neg_smul, sub_neg_eq_add, ← add_smul]
  have hcoef :
      f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 +
      f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 +
      u0.unit⁻¹.1 * u1.unit⁻¹.1 = 0 := by
    have h0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have h1 : f 1 * u1.unit⁻¹.1 = 1 := isUnit_mul_inv u1
    have h2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have h3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 +
          f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 + u0.unit⁻¹.1 * u1.unit⁻¹.1
        = (f 0 * u0.unit⁻¹.1) * (f 4 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) +
          (f 1 * u1.unit⁻¹.1) * (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) +
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u0.unit⁻¹.1 * u1.unit⁻¹.1) := by
          rw [h0, h1, h2, h3]; ring
      _ = (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
            (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) := by ring
      _ = 0 := by rw [hrel, zero_mul]
  rw [hcoef, zero_smul]

omit [CharZero K] in
/-- Čech equation (2/5): `(0, 1, 2, 4)` (duality image of `(0, 1, 2, 3)`!). -/
lemma cech_0124 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u4 : IsUnit (f 4)) :
    rawA124 (K := K) f u1 u2 u4 - rawA024 f u0 u2 u4 + rawA014 f u0 u1 u4 = 0 := by
  have h := cech_0123 (K := K) (swapF_rel hrel) u2 u1 u0 u4
  simp only [rawA124, rawA024, rawA014]
  have hneg : -(rawA123 (K := K) (swapF f) u1 u0 u4 - rawA023 (swapF f) u2 u0 u4 +
      rawA013 (swapF f) u2 u1 u4) = 0 := by rw [h, neg_zero]
  rw [← hneg]; abel

/-- Čech equation (3/5): `(0, 1, 3, 4)`. -/
lemma cech_0134 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA134 (K := K) f u1 u3 u4 - rawA034 f u0 u3 u4 + rawA014 f u0 u1 u4 - rawA013 f u0 u1 u3 = 0 := by
  set ω0 := covDer (K := K) (f 4) u4 2 (f 0)
  set ω1 := covDer (K := K) (f 4) u4 3 (f 1)
  set ω2 := covDer (K := K) (f 4) u4 2 (f 2)
  set ω3 := covDer (K := K) (f 4) u4 4 (f 3)
  set ω5 := covDer (K := K) (f 4) u4 3 (f 5)
  have hω11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
  have hω33 : ω3 * ω3 = 0 := covDer_mul_self _ _ _ _
  have hω31 : ω3 * ω1 = -(ω1 * ω3) := covDer_anticomm (f 4) u4 4 3 (f 3) (f 1)
  have h013 : rawA013 (K := K) f u0 u1 u3 =
      (u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) -
      (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
      (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
    unfold rawA013
    rw [covDer_change_ref (f 3) (f 4) u3 u4 2 (f 0), covDer_change_ref (f 3) (f 4) u3 u4 3 (f 1)]
    have h24 : ((2 : ℤ) : K) / 4 = (1 / 2 : K) := by norm_num
    have h34 : ((3 : ℤ) : K) / 4 = (3 / 4 : K) := by norm_num
    rw [h24, h34]
    have h1 : (ω0 - (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • ω3)) *
        (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) =
        ω0 * ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, hω33, smul_zero, sub_zero]
      rw [hω31, smul_neg, smul_neg, sub_neg_eq_add]
    rw [h1, smul_add, smul_sub, smul_comm _ (3 / 4 : K), smul_comm _ (1 / 2 : K),
        smul_smul, smul_smul]
    have hc1 : u0.unit⁻¹.1 * u1.unit⁻¹.1 * (f 1 * u3.unit⁻¹.1) = u0.unit⁻¹.1 * u3.unit⁻¹.1 := by
      linear_combination (u0.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u1
    have hc0 : u0.unit⁻¹.1 * u1.unit⁻¹.1 * (f 0 * u3.unit⁻¹.1) = u1.unit⁻¹.1 * u3.unit⁻¹.1 := by
      linear_combination (u1.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u0
    rw [hc1, hc0]
  have h014 : rawA014 (K := K) f u0 u1 u4 =
      (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω1) +
      (u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) +
      (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω5 * ω1) := by
    simp only [rawA014, rawA123, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hrel4 : f 3 • ω2 = -(f 2 • ω3 + f 4 • ω0 + f 5 • ω1 + f 1 • ω5) :=
      eq_neg_of_add_eq_zero_left (by rw [← covDer4_rel (K := K) hrel u4]; abel)
    have hpull : (f 3 * u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω2 * ω1) =
        (u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1) • ((f 3 • ω2) * ω1) := by
      rw [smul_mul_assoc, smul_smul]; congr 1; ring
    rw [hpull, hrel4, neg_mul, smul_neg, neg_neg]
    simp only [add_mul, smul_mul_assoc, hω11, smul_zero, add_zero, smul_add, smul_smul]
    have c1 : u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * f 2 =
        f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    have c2 : u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * f 4 = u0.unit⁻¹.1 * u1.unit⁻¹.1 := by
      linear_combination (u0.unit⁻¹.1 * u1.unit⁻¹.1) * isUnit_inv_mul u4
    have c3 : u1.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1 * f 1 = u0.unit⁻¹.1 * u4.unit⁻¹.1 := by
      linear_combination (u0.unit⁻¹.1 * u4.unit⁻¹.1) * isUnit_inv_mul u1
    rw [c1, c2, c3]
  rw [h013, h014]
  change (-(1 / 2 : K)) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) -
      ((3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) +
      ((f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω3 * ω1) +
        (u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) +
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω5 * ω1)) -
      ((u0.unit⁻¹.1 * u1.unit⁻¹.1) • (ω0 * ω1) -
        (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) = 0
  rw [covDer_anticomm (f 4) u4 4 3 (f 3) (f 1), covDer_anticomm (f 4) u4 3 3 (f 5) (f 1)]
  simp only [smul_neg, neg_smul]
  have h13 : -((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
      (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) = 0 := by
    have hhalf : -((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
        (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) =
        -((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_eq_add_neg, ← neg_add, ← add_smul]
      have h1 : (1 / 2 : K) + (1 / 2 : K) = 1 := by norm_num
      rw [h1, one_smul]
    have hsum : -(u1.unit⁻¹.1 * u3.unit⁻¹.1) -
        f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
        f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 = 0 := by
      have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
      have hu1 : f 1 * u1.unit⁻¹.1 = 1 := isUnit_mul_inv u1
      have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
      have hu4 : f 4 * u4.unit⁻¹.1 = 1 := isUnit_mul_inv u4
      calc
        -(u1.unit⁻¹.1 * u3.unit⁻¹.1) -
            f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 -
            f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1
          = -((f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * (u1.unit⁻¹.1 * u3.unit⁻¹.1)) -
            (f 1 * u1.unit⁻¹.1) * (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) -
            (f 3 * u3.unit⁻¹.1) * (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) := by
            rw [hu0, hu1, hu3, hu4]; ring
        _ = -(f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
              (u0.unit⁻¹.1 * u1.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) := by ring
        _ = 0 := by rw [hrel, neg_zero, zero_mul]
    have hre : -((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3)) =
        (-((1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
          (1 / 2 : K) • ((u1.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω3))) -
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (f 2 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) := by abel
    rw [hre, hhalf, ← neg_smul, ← sub_smul, ← sub_smul, hsum, zero_smul]
  rw [← h13]; abel

/-- Čech equation (4/5): `(1, 2, 3, 4)` (duality image of `(0, 1, 3, 4)`!). -/
lemma cech_1234 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u1 : IsUnit (f 1)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA234 (K := K) f u2 u3 u4 - rawA134 f u1 u3 u4 + rawA124 f u1 u2 u4 - rawA123 f u1 u2 u3 = 0 := by
  have h := cech_0134 (K := K) (swapF_rel hrel) u2 u1 u4 u3
  have h134 := rawA134_swap (K := K) f u1 u3 u4
  have h014 : rawA014 (K := K) (swapF f) u2 u1 u3 = -rawA123 (K := K) f u1 u2 u3 := by
    unfold rawA014
    have hcongr : ∀ (g : Fin 6 → A) (hg : g = f) (a b c),
        rawA123 (K := K) g a b c = rawA123 (K := K) f u1 u2 u3 := by
      rintro _ rfl _ _ _; rfl
    exact congrArg Neg.neg (hcongr (swapF (swapF f)) (swapF_swapF f) _ _ _)
  rw [h134, h014] at h
  change -rawA034 (K := K) (swapF f) u2 u4 u3 - rawA134 f u1 u3 u4 +
      (-rawA013 (K := K) (swapF f) u2 u1 u4) - rawA123 f u1 u2 u3 = 0
  rw [← h]; abel

/-- Čech equation (5/5): `(0, 2, 3, 4)` (direct, zero division by `f 1`!). -/
lemma cech_0234 {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    (u0 : IsUnit (f 0)) (u2 : IsUnit (f 2)) (u3 : IsUnit (f 3)) (u4 : IsUnit (f 4)) :
    rawA234 (K := K) f u2 u3 u4 - rawA034 f u0 u3 u4 + rawA024 f u0 u2 u4 - rawA023 f u0 u2 u3 = 0 := by
  set ω0 := covDer (K := K) (f 4) u4 2 (f 0)
  set ω1 := covDer (K := K) (f 4) u4 3 (f 1)
  set ω2 := covDer (K := K) (f 4) u4 2 (f 2)
  set ω3 := covDer (K := K) (f 4) u4 4 (f 3)
  set ω5 := covDer (K := K) (f 4) u4 3 (f 5)
  have hω11 : ω1 * ω1 = 0 := covDer_mul_self _ _ _ _
  have hω33 : ω3 * ω3 = 0 := covDer_mul_self _ _ _ _
  have hω31 : ω3 * ω1 = -(ω1 * ω3) := covDer_anticomm (f 4) u4 4 3 (f 3) (f 1)
  have hω35 : ω3 * ω5 = -(ω5 * ω3) := covDer_anticomm (f 4) u4 4 3 (f 3) (f 5)
  have hω51 : ω5 * ω1 = -(ω1 * ω5) := covDer_anticomm (f 4) u4 3 3 (f 5) (f 1)
  have hrel4 : f 3 • ω2 = -(f 2 • ω3 + f 4 • ω0 + f 5 • ω1 + f 1 • ω5) :=
    eq_neg_of_add_eq_zero_left (by rw [← covDer4_rel (K := K) hrel u4]; abel)
  have h24 : ((2 : ℤ) : K) / 4 = (1 / 2 : K) := by norm_num
  have h34 : ((3 : ℤ) : K) / 4 = (3 / 4 : K) := by norm_num
  have h44 : ((4 : ℤ) : K) / 4 = 1 := by norm_num
  -- 1. Expand `-rawA023` in ref `4`:
  have h023 : -rawA023 (K := K) f u0 u2 u3 =
      (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) -
      (3 / 4 : K) • ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) +
      (1 / 2 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) := by
    unfold rawA023
    rw [neg_smul, neg_neg,
        covDer_change_ref (f 3) (f 4) u3 u4 2 (f 0),
        covDer_change_ref (f 3) (f 4) u3 u4 3 (f 1), h24, h34]
    have hprod : (ω0 - (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • ω3)) *
        (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) =
        ω0 * ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
        (1 / 2 : K) • ((f 0 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, hω33, smul_zero, sub_zero]
      rw [hω31, smul_neg, smul_neg, sub_neg_eq_add]
    rw [hprod, smul_add, smul_sub, smul_comm _ (3 / 4 : K), smul_comm _ (1 / 2 : K),
        smul_smul, smul_smul]
    have c1 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 1 * u3.unit⁻¹.1) =
        f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
    have c2 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 0 * u3.unit⁻¹.1) =
        f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by
      linear_combination (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u0
    rw [c1, c2]
  -- 2. Expand `rawA234` in ref `4` and eliminate `f₃ ω₂`:
  have h234 : rawA234 (K := K) f u2 u3 u4 =
      (-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
      (1 / 2 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
      (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) := by
    simp only [rawA234, rawA034, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [covDer_change_ref (f 3) (f 4) u3 u4 2 (f 2),
        covDer_change_ref (f 3) (f 4) u3 u4 3 (f 1),
        covDer_change_ref (f 3) (f 4) u3 u4 4 (f 4),
        covDer_change_ref (f 3) (f 4) u3 u4 3 (f 5),
        covDer_self, zero_sub, h24, h34, h44, one_smul]
    have hp1 : (ω2 - (1 / 2 : K) • ((f 2 * u3.unit⁻¹.1) • ω3)) * (-((f 4 * u3.unit⁻¹.1) • ω3)) =
        -((f 4 * u3.unit⁻¹.1) • (ω2 * ω3)) := by
      rw [sub_mul, mul_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
          hω33, smul_zero, smul_zero, smul_zero, neg_zero, sub_zero]
    have hp2 : (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) * (-((f 4 * u3.unit⁻¹.1) • ω3)) =
        -((f 4 * u3.unit⁻¹.1) • (ω1 * ω3)) := by
      rw [sub_mul, mul_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
          hω33, smul_zero, smul_zero, smul_zero, neg_zero, sub_zero]
    have hp3 : (ω1 - (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • ω3)) *
        (ω5 - (3 / 4 : K) • ((f 5 * u3.unit⁻¹.1) • ω3)) =
        ω1 * ω5 - (3 / 4 : K) • ((f 5 * u3.unit⁻¹.1) • (ω1 * ω3)) +
        (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω5 * ω3)) := by
      rw [sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, hω33, smul_zero, sub_zero]
      rw [hω35, smul_neg, smul_neg, sub_neg_eq_add]
    rw [hp1, hp2, hp3]
    have ht1 : -((3 / 4 : K) • ((u2.unit⁻¹.1 * u4.unit⁻¹.1) • (-((f 4 * u3.unit⁻¹.1) • (ω2 * ω3))))) =
        (-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
        (3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) -
        (3 / 4 : K) • ((f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3)) := by
      rw [smul_neg, smul_neg, neg_neg, smul_smul]
      have hc : u2.unit⁻¹.1 * u4.unit⁻¹.1 * (f 4 * u3.unit⁻¹.1) =
          u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 3 := by
        linear_combination (u2.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u4 -
          (u2.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u3
      rw [hc, ← smul_smul, ← smul_mul_assoc, hrel4, neg_mul, smul_neg, smul_neg]
      simp only [add_mul, smul_mul_assoc, hω33, smul_zero, zero_add, smul_add, smul_smul]
      have a0 : u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 4 = f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      have a1 : u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 5 = f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      have a5 : u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 * f 1 = f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      rw [a0, a1, a5, neg_smul, neg_add, neg_add]; abel
    have ht2 : -((f 5 * u2.unit⁻¹.1 * u4.unit⁻¹.1 * u3.unit⁻¹.1) • (-((f 4 * u3.unit⁻¹.1) • (ω1 * ω3)))) =
        (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) := by
      rw [smul_neg, neg_neg, smul_smul]
      congr 1
      linear_combination (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) * isUnit_inv_mul u4
    have ht3 : (u2.unit⁻¹.1 * u3.unit⁻¹.1) •
        (ω1 * ω5 - (3 / 4 : K) • ((f 5 * u3.unit⁻¹.1) • (ω1 * ω3)) +
          (3 / 4 : K) • ((f 1 * u3.unit⁻¹.1) • (ω5 * ω3))) =
        (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) -
        (3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
        (3 / 4 : K) • ((f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3)) := by
      rw [smul_add, smul_sub, smul_comm _ (3 / 4 : K), smul_comm _ (3 / 4 : K),
          smul_smul, smul_smul]
      have c5 : u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 5 * u3.unit⁻¹.1) = f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      have c1 : u2.unit⁻¹.1 * u3.unit⁻¹.1 * (f 1 * u3.unit⁻¹.1) = f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by ring
      rw [c5, c1]
    have hcoeff13 : -((3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3))) +
        (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) -
        (3 / 4 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) =
        -((1 / 2 : K) • ((f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3))) := by
      set z := (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)
      have h1 : -((3 / 4 : K) • z) + z - (3 / 4 : K) • z =
          ((-(3 / 4 : K)) + 1 - (3 / 4 : K)) • z := by
        rw [sub_smul, add_smul, neg_smul, one_smul]
      rw [h1, show (-(3 / 4 : K)) + 1 - (3 / 4 : K) = -(1 / 2 : K) by norm_num, neg_smul]
    rw [neg_sub, sub_eq_add_neg, neg_add, ht1, ht2, ht3]
    calc
      ((u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) -
          (3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) +
          (3 / 4 : K) • (f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3)) +
          ((-(3 / 4 : K)) • (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) -
            (3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) -
            (3 / 4 : K) • (f 1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω5 * ω3) +
            (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3))
        = (-(3 / 4 : K)) • (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) +
          (-((3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
            (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) -
            (3 / 4 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) +
          (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) := by abel
      _ = _ := by rw [hcoeff13]; abel
  -- 3. Expand `rawA024` via `covDer4_rel`:
  have h024 : rawA024 (K := K) f u0 u2 u4 =
      (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) +
      (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) := by
    simp only [rawA024, rawA023, swapF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      neg_smul, neg_neg]
    have hpull : (f 5 * u2.unit⁻¹.1 * u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω2 * ω1) =
        (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • ((f 3 • ω2) * ω1) := by
      rw [smul_mul_assoc, smul_smul]
      congr 1
      linear_combination -(f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u4.unit⁻¹.1) * isUnit_inv_mul u3
    rw [hpull, hrel4, neg_mul, smul_neg]
    simp only [add_mul, smul_mul_assoc, hω11, smul_zero, add_zero, smul_add, smul_smul]
    rw [hω31, hω51]
    simp only [smul_neg, neg_add, neg_neg]
    have c1 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * f 2 =
        f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
      linear_combination (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) * isUnit_inv_mul u2
    have c2 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * f 4 =
        f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 := by
      linear_combination (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) * isUnit_inv_mul u4
    have c3 : f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 * f 1 =
        f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by ring
    rw [c1, c2, c3]; abel
  -- 4. Combine all 4 terms:
  have hsum03 : -(f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) -
      u0.unit⁻¹.1 * u3.unit⁻¹.1 -
      f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 = 0 := by
    have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    calc
      -(f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) - u0.unit⁻¹.1 * u3.unit⁻¹.1 -
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2
        = -((f 0 * u0.unit⁻¹.1) * (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2)) -
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u0.unit⁻¹.1 * u3.unit⁻¹.1) -
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2 := by
          rw [hu0, hu2, hu3]; ring
      _ = -(f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
            (u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) := by ring
      _ = 0 := by rw [hrel, neg_zero, zero_mul]
  have hsum15 : u2.unit⁻¹.1 * u3.unit⁻¹.1 + u0.unit⁻¹.1 * u4.unit⁻¹.1 +
      f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 = 0 := by
    have hu0 : f 0 * u0.unit⁻¹.1 = 1 := isUnit_mul_inv u0
    have hu2 : f 2 * u2.unit⁻¹.1 = 1 := isUnit_mul_inv u2
    have hu3 : f 3 * u3.unit⁻¹.1 = 1 := isUnit_mul_inv u3
    have hu4 : f 4 * u4.unit⁻¹.1 = 1 := isUnit_mul_inv u4
    calc
      u2.unit⁻¹.1 * u3.unit⁻¹.1 + u0.unit⁻¹.1 * u4.unit⁻¹.1 +
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1
        = (f 0 * u0.unit⁻¹.1) * (f 4 * u4.unit⁻¹.1) * (u2.unit⁻¹.1 * u3.unit⁻¹.1) +
          (f 2 * u2.unit⁻¹.1) * (f 3 * u3.unit⁻¹.1) * (u0.unit⁻¹.1 * u4.unit⁻¹.1) +
          f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1 := by
          rw [hu0, hu2, hu3, hu4]; ring
      _ = (f 2 * f 3 + f 0 * f 4 + f 1 * f 5) *
            (u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) := by ring
      _ = 0 := by rw [hrel, zero_mul]
  have hkill03 : (-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
      (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) -
      (3 / 4 : K) • ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) = 0 := by
    calc
      _ = (3 / 4 : K) • ((-(f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) -
            u0.unit⁻¹.1 * u3.unit⁻¹.1 -
            f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) := by
          rw [sub_smul, sub_smul, neg_smul, smul_sub, smul_sub, neg_smul, smul_neg]
      _ = 0 := by rw [hsum03, zero_smul, smul_zero]
  have hkill15 : (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) +
      (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) +
      (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) = 0 := by
    rw [← add_smul, ← add_smul, hsum15, zero_smul]
  have h034_def : rawA034 (K := K) f u0 u3 u4 =
      (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) +
      (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
      (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) := rfl
  rw [sub_eq_add_neg _ (rawA023 f u0 u2 u3), h234, h034_def, h024, h023]
  have hcomb : ((-(3 / 4 : K)) • (f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) -
      (1 / 2 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3) +
      (u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5)) -
      ((3 / 4 : K) • (u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3) +
        (f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) +
      ((f 5 * u0.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω3) -
        (f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) +
        (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) +
      ((f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω1) -
        (3 / 4 : K) • (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3) +
        (1 / 2 : K) • (f 5 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω1 * ω3)) =
      ((-(3 / 4 : K)) • ((f 4 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3)) -
        (3 / 4 : K) • ((u0.unit⁻¹.1 * u3.unit⁻¹.1) • (ω0 * ω3)) -
        (3 / 4 : K) • ((f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 ^ 2) • (ω0 * ω3))) +
      ((u2.unit⁻¹.1 * u3.unit⁻¹.1) • (ω1 * ω5) +
        (u0.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5) +
        (f 1 * f 5 * u0.unit⁻¹.1 * u2.unit⁻¹.1 * u3.unit⁻¹.1 * u4.unit⁻¹.1) • (ω1 * ω5)) := by abel
  rw [hcomb, hkill03, hkill15, add_zero]

end CharZeroProof

lemma gysinA_scale [CharZero K] (L : Aˣ) (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) (scaleF L f) i j k = gysinA (K := K) f i j k := by
  have hu_iff : ∀ r : Fin 6, IsUnit (scaleF L f r) ↔ IsUnit (f r) := fun r => by
    constructor
    · intro h
      have h1 := ((L⁻¹ : Aˣ).isUnit.pow (gysinWt r)).mul h
      have heq : (L⁻¹ : Aˣ).1 ^ gysinWt r * scaleF L f r = f r := by
        dsimp only [scaleF]
        rw [← mul_assoc, L_inv_pow_mul, one_mul]
      rwa [heq] at h1
    · exact scale_unit L r
  have hord : ∀ a b c : Fin 5, gysinAOrd (K := K) (scaleF L f) a b c = gysinAOrd (K := K) f a b c := by
    intro a b c
    apply Subtype.ext
    unfold gysinAOrd
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3)
      · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 1).mpr h.2.1, (hu_iff 3).mpr h.2.2⟩, dif_pos h]
        exact rawA013_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 3).mpr h.2.2⟩, dif_pos h]
        exact rawA023_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · rw [dif_pos ⟨(hu_iff 1).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 3).mpr h.2.2⟩, dif_pos h]
        exact rawA123_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · rw [dif_pos ⟨(hu_iff 1).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dif_pos h]
        exact rawA124_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 1).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dif_pos h]
        exact rawA014_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 2).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dif_pos h]
        exact rawA024_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · rw [dif_pos ⟨(hu_iff 1).mpr h.1, (hu_iff 3).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dif_pos h]
        exact rawA134_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 3).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dif_pos h]
        exact rawA034_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · rw [dif_pos ⟨(hu_iff 2).mpr h.1, (hu_iff 3).mpr h.2.1, (hu_iff 4).mpr h.2.2⟩, dif_pos h]
        exact rawA234_scale L f h.1 h.2.1 h.2.2
      · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
    · rfl
  unfold gysinA
  split_ifs <;> simp [hord]

lemma gysinB_scale [CharZero K] (L : Aˣ) (f : Fin 6 → A) (i j : Fin 5) :
    gysinB (K := K) (scaleF L f) i j = gysinB (K := K) f i j := by
  have hu_iff : ∀ r : Fin 6, IsUnit (scaleF L f r) ↔ IsUnit (f r) := fun r => by
    constructor
    · intro h
      have h1 := ((L⁻¹ : Aˣ).isUnit.pow (gysinWt r)).mul h
      have heq : (L⁻¹ : Aˣ).1 ^ gysinWt r * scaleF L f r = f r := by
        dsimp only [scaleF]
        rw [← mul_assoc, L_inv_pow_mul, one_mul]
      rwa [heq] at h1
    · exact scale_unit L r
  apply Subtype.ext
  unfold gysinB
  split
  · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3)
    · rw [dif_pos ⟨(hu_iff 2).mpr h.1, (hu_iff 3).mpr h.2⟩, dif_pos h]
      exact rawB23_scale L f h.1 h.2
    · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
  · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3)
    · rw [dif_pos ⟨(hu_iff 2).mpr h.1, (hu_iff 3).mpr h.2⟩, dif_pos h]
      simpa only [Submodule.coe_neg] using congrArg Neg.neg (rawB23_scale L f h.1 h.2)
    · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
  · by_cases h : IsUnit (f 0) ∧ IsUnit (f 4)
    · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 4).mpr h.2⟩, dif_pos h]
      exact rawB04_scale L f h.1 h.2
    · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
  · by_cases h : IsUnit (f 0) ∧ IsUnit (f 4)
    · rw [dif_pos ⟨(hu_iff 0).mpr h.1, (hu_iff 4).mpr h.2⟩, dif_pos h]
      simpa only [Submodule.coe_neg] using congrArg Neg.neg (rawB04_scale L f h.1 h.2)
    · rw [dif_neg (by simpa [hu_iff] using h), dif_neg h]
  · rfl

/-- Full Čech 2-cocycle identity `δ a = 0` for ALL `i₀ i₁ i₂ i₃ : Fin 5`! -/
theorem gysinA_cech [CharZero K] {f : Fin 6 → A} (hrel : f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0)
    {i₀ i₁ i₂ i₃ : Fin 5}
    (u₀ : IsUnit (f i₀.castSucc)) (u₁ : IsUnit (f i₁.castSucc))
    (u₂ : IsUnit (f i₂.castSucc)) (u₃ : IsUnit (f i₃.castSucc)) :
    gysinA (K := K) f i₁ i₂ i₃ - gysinA f i₀ i₂ i₃ + gysinA f i₀ i₁ i₃ - gysinA f i₀ i₁ i₂ = 0 := by
  refine alt3_cech_eq_zero (fun r => IsUnit (f r.castSucc)) (gysinA (K := K) f)
    (gysinA_swap01 f) (gysinA_swap12 f) (gysinA_diag01 f) ?_ u₀ u₁ u₂ u₃
  intro a b c d ua ub uc ud hab hbc hcd
  apply Subtype.ext
  have hfin : (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
      (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
      (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨
      (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
      (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) := by
    clear * - a b c d hab hbc hcd; revert a b c d hab hbc hcd; decide
  rcases hfin with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub
    have h2 : IsUnit (f 2) := uc; have h3 : IsUnit (f 3) := ud
    simpa [gysinA, gysinAOrd, h0, h1, h2, h3] using cech_0123 (K := K) hrel h0 h1 h2 h3
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub
    have h2 : IsUnit (f 2) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h0, h1, h2, h4] using cech_0124 (K := K) hrel h0 h1 h2 h4
  · have h0 : IsUnit (f 0) := ua; have h1 : IsUnit (f 1) := ub
    have h3 : IsUnit (f 3) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h0, h1, h3, h4] using cech_0134 (K := K) hrel h0 h1 h3 h4
  · have h0 : IsUnit (f 0) := ua; have h2 : IsUnit (f 2) := ub
    have h3 : IsUnit (f 3) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h0, h2, h3, h4] using cech_0234 (K := K) hrel h0 h2 h3 h4
  · have h1 : IsUnit (f 1) := ua; have h2 : IsUnit (f 2) := ub
    have h3 : IsUnit (f 3) := uc; have h4 : IsUnit (f 4) := ud
    simpa [gysinA, gysinAOrd, h1, h2, h3, h4] using cech_1234 (K := K) hrel h1 h2 h3 h4

end ScaleCechProof

end FptCech

end

universe u v

theorem solution : FptCech.GysinAlgScaleCechBundle.{u, v} where
  gysinA_scale := fun {_} _ _ {_} _ _ L f i j k =>
    FptCech.gysinA_scale L f i j k
  gysinB_scale := fun {_} _ _ {_} _ _ L f i j =>
    FptCech.gysinB_scale L f i j
  gysinA_cech := fun {_} _ _ {_} _ _ {_} hrel {_ _ _ _} u0 u1 u2 u3 =>
    FptCech.gysinA_cech hrel u0 u1 u2 u3
