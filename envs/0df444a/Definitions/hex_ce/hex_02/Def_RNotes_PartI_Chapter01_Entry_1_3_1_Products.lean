-- Prove2me | Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
-- name    : RNotes_PartI_Chapter01_Entry_1_3_1_Products
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:46:23.28918+00:00
-- url     : https://prove2.me/theorems/ce02b3de-8b30-59de-848a-d6a8848caecf
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Entry_1_3_1_Products
-- statement:
--   Support module `RNotes.PartI.Chapter01.Entry_1_3_1_Products` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Entry_1_3_1_Products of the rnote repository at 10f18208.

import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_3e.hex_57.Def_RNotes_PartI_Chapter01_Entry_1_2_2_First
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_ca.hex_cf.Def_RNotes_PartII_Chapter05_Entry_5_3_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Product normalization for Part I, Entry 1.3.1

The two numerators from Entry 1.2.2 are evaluated by two specializations
of the already proved cleared Entry 1.2.1 identity.  A single bilateral
index shift handles the reciprocal parameter in the second specialization.
Jacobi's product then gives the reciprocal ratio `U`.  All quotient
cancellations are supported by disk nonvanishing, and zero is included.
-/
namespace RNotes.PartI.Chapter01.Entry_1_3_1_Products
open RNotes
open Filter Topology

/-- The residue product `(q^k;q^5)_∞`, with natural powers of the base. -/
noncomputable def residueProduct (q : ℂ) (k : ℕ) : ℂ :=
  qPochhammerInfinity (q^k) (q^5)

/-- The reciprocal product ratio, written without fifth-root powers.
Identification with the source continued fraction is a separate obligation. -/
noncomputable def U (q : ℂ) : ℂ :=
  (residueProduct q 1 * residueProduct q 4) /
    (residueProduct q 2 * residueProduct q 3)

/-- Every positive power of a disk base remains in the disk. -/
theorem norm_power_lt_one (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

/-- The residue products have no zero factor anywhere on the open disk. -/
theorem residueProduct_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    residueProduct q k ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one (q^k) (q^5)
    (norm_power_lt_one q hq k hk) (norm_power_lt_one q hq 5 (by norm_num))

/-- Nonvanishing of the source product ratio, including at zero. -/
theorem U_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : U q ≠ 0 := by
  exact div_ne_zero
    (mul_ne_zero (residueProduct_ne_zero q hq 1 (by norm_num))
      (residueProduct_ne_zero q hq 4 (by norm_num)))
    (mul_ne_zero (residueProduct_ne_zero q hq 2 (by norm_num))
      (residueProduct_ne_zero q hq 3 (by norm_num)))

@[simp] theorem U_zero : U 0 = 1 := by
  simp [U, residueProduct]

/-- Euler's product is the direct theta specialization, with the origin
handled before the nondegenerate Jacobi-product theorem. -/
theorem theta_euler (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanTheta (-q) (-(q^2)) = eulerFunction q := by
  by_cases hz : q=0
  · simp [hz, ramanujanTheta_right_zero]
  · exact PartII.Chapter05.Entry_5_3_6.thetaMinus_eq_euler q hq hz

/-- Jacobi's two complementary residue products at a fifth-power base. -/
theorem theta_residue_product (q : ℂ) (hq : ‖q‖ < 1) (i j : ℕ)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i+j=5) :
    ramanujanTheta (-(q^i)) (-(q^j)) =
      residueProduct q i * residueProduct q j * eulerFunction (q^5) := by
  by_cases hz : q=0
  · simp [hz, hi, hj, residueProduct, ramanujanTheta_right_zero]
  have hp : (-(q^i)) * (-(q^j)) = q^5 := by
    rw [neg_mul_neg, ← pow_add, hij]
  rw [ramanujanTheta_eq_thetaProduct _ _ (neg_ne_zero.mpr (pow_ne_zero i hz))
    (neg_ne_zero.mpr (pow_ne_zero j hz)) (by rw [hp]; exact norm_power_lt_one q hq 5 (by norm_num)),
    ramanujanThetaProduct, hp]
  simp only [neg_neg, residueProduct, eulerFunction]

/-- Both theta denominators used below are nonzero throughout the disk. -/
theorem theta_residue_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (i j : ℕ)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i+j=5) :
    ramanujanTheta (-(q^i)) (-(q^j)) ≠ 0 := by
  rw [theta_residue_product q hq i j hi hj hij]
  exact mul_ne_zero (mul_ne_zero (residueProduct_ne_zero q hq i hi)
    (residueProduct_ne_zero q hq j hj))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (norm_power_lt_one q hq 5 (by norm_num)) (norm_power_lt_one q hq 5 (by norm_num)))

/-- The ratio of the two direct theta products is exactly the source `U`. -/
theorem U_eq_theta_ratio (q : ℂ) (hq : ‖q‖ < 1) :
    U q = ramanujanTheta (-q) (-(q^4)) / ramanujanTheta (-(q^2)) (-(q^3)) := by
  have he : eulerFunction (q^5) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (norm_power_lt_one q hq 5 (by norm_num)) (norm_power_lt_one q hq 5 (by norm_num))
  rw [show -q = -(q^1) by simp, theta_residue_product q hq 1 4 (by norm_num) (by norm_num) (by norm_num),
    theta_residue_product q hq 2 3 (by norm_num) (by norm_num) (by norm_num)]
  simp only [U, mul_div_mul_right _ _ he]

/-- The first Entry 1.2.1 specialization is exactly the `P` numerator. -/
theorem NP_core (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_1_2_2.NP 1 q * ramanujanTheta (-q) (-(q^4)) =
      ramanujanTheta (-(q^2)) (-(q^3)) * eulerFunction (q^5) := by
  have h := Entry_1_2_1.crossMultiplied (q^2) q (by
    unfold Entry_1_2_1.sourceDomain
    convert norm_power_lt_one q hq 5 (by norm_num) using 1 <;> (try rfl)
    congr 1
    ring)
  simpa only [Entry_1_2_1.crossMultipliedStatement, Entry_1_2_1.lhs,
    Entry_1_2_1.denominator, Entry_1_2_1.numerator, Entry_1_2_2.NP,
    one_pow, one_mul, show (q^2)^2*q^3=q^7 by ring,
    show q^2*q^6=q^8 by ring, show (q^2)^2*q^9=q^13 by ring,
    show q^2*q=q^3 by ring, show q^2*q^2=q^4 by ring,
    show q^2*q^3=q^5 by ring] using h

/-- The `P` numerator is Euler's fifth-base product divided by `U`. -/
theorem NP_eq (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_1_2_2.NP 1 q = eulerFunction (q^5) / U q := by
  have h := NP_core q hq
  have h14 : ramanujanTheta (-q) (-(q^4)) ≠ 0 := by
    simpa using theta_residue_ne_zero q hq 1 4 (by norm_num) (by norm_num) (by norm_num)
  have h23 := theta_residue_ne_zero q hq 2 3 (by norm_num) (by norm_num) (by norm_num)
  rw [U_eq_theta_ratio q hq]
  field_simp
  linear_combination h

/-- One bilateral index shift removes the reciprocal theta parameter in
the second Entry 1.2.1 specialization. -/
theorem reciprocal_theta_shift (q : ℂ) (hq0 : q ≠ 0) :
    ramanujanTheta (-(q⁻¹)) (-(q^16)) =
      -(q⁻¹)*ramanujanTheta (-q) (-(q^14)) := by
  have hp : (-(q⁻¹)) * (-(q^16)) = q^15 := by field_simp
  have h := ramanujanTheta_galois_shift (-(q⁻¹)) (-(q^16)) 1
    (by rw [hp]; exact pow_ne_zero _ hq0)
  rw [hp] at h
  norm_num [thetaForwardExponent, thetaBackwardExponent] at h
  have ha : q⁻¹*q^15 = q^14 := by field_simp
  have hb : q^16*(q^15)⁻¹ = q := by field_simp
  rw [ha, hb, Entry_1_2_2_Probe.ramanujanTheta_swap (-(q^14)) (-q)] at h
  simpa only [neg_mul] using h

/-- The second specialization is exactly the cleared `Q` numerator
identity; the reciprocal parameter has been eliminated by a proved shift. -/
theorem NQ_core (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Entry_1_2_2.NQ 1 q * ramanujanTheta (-(q^2)) (-(q^3)) =
      ramanujanTheta (-q) (-(q^4)) * eulerFunction (q^5) := by
  have hp : q⁻¹*(q^2)^3 = q^5 := by field_simp
  have h := Entry_1_2_1.crossMultiplied q⁻¹ (q^2) (by
    unfold Entry_1_2_1.sourceDomain
    rw [hp]
    exact norm_power_lt_one q hq 5 (by norm_num))
  have ha : (q⁻¹)^2*(q^2)^3 = q^4 := by field_simp
  have hb : q⁻¹*(q^2)^6 = q^11 := by field_simp
  have hc : (q⁻¹)^2*(q^2)^9 = q^16 := by field_simp
  have hd : q⁻¹*q^4 = q^3 := by field_simp
  have he : q⁻¹*q^2 = q := by field_simp
  simp only [Entry_1_2_1.crossMultipliedStatement, Entry_1_2_1.lhs,
    Entry_1_2_1.denominator, Entry_1_2_1.numerator,
    ha, hb, hc, he, hp, show (q^2)^2 = q^4 by ring, hd] at h
  rw [reciprocal_theta_shift q hq0,
    Entry_1_2_2_Probe.ramanujanTheta_swap (-(q^4)) (-q)] at h
  have hcoef : q^2*(-q⁻¹) = -q := by field_simp
  rw [← mul_assoc (q^2) (-q⁻¹), hcoef] at h
  simpa only [Entry_1_2_2.NQ, one_pow, one_mul, sub_eq_add_neg, neg_mul] using h

/-- The `Q` numerator is Euler's fifth-base product multiplied by `U`. -/
theorem NQ_eq (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_1_2_2.NQ 1 q = eulerFunction (q^5) * U q := by
  by_cases hq0 : q=0
  · simp [hq0, Entry_1_2_2.NQ, ramanujanTheta_right_zero]
  have h := NQ_core q hq hq0
  have h23 := theta_residue_ne_zero q hq 2 3 (by norm_num) (by norm_num) (by norm_num)
  rw [U_eq_theta_ratio q hq]
  field_simp
  linear_combination h

/-- The common normalization factor of Entry 1.2.2 is an Euler product. -/
theorem A_eq (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_1_2_2.A 1 q = eulerFunction (q^5) := by
  simpa only [Entry_1_2_2.A, one_pow, one_mul, show (q^5)^2 = q^10 by ring] using
    theta_euler (q^5) (norm_power_lt_one q hq 5 (by norm_num))

/-- The first cleared Entry 1.2.2 identity becomes the reciprocal product
identity used in Entry 1.3.1.  It includes the zero fifth root and avoids
all principal-root conventions. -/
theorem reciprocal_identity (r : ℂ) (hr : ‖r‖ < 1) :
    eulerFunction r = eulerFunction (r^25) * (1/U (r^5) - r - r^2*U (r^5)) := by
  have hr5 := norm_power_lt_one r hr 5 (by norm_num)
  have h := Entry_1_2_2.firstCleared 1 r (by
    simpa only [Entry_1_2_2.sourceDomain, one_mul] using
      norm_power_lt_one r hr 3 (by norm_num))
  rw [NP_eq (r^5) hr5, NQ_eq (r^5) hr5, A_eq (r^5) hr5] at h
  simp only [Entry_1_2_2.T, one_mul, show (r^5)^5 = r^25 by ring] at h
  rw [theta_euler r hr] at h
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination -h

end RNotes.PartI.Chapter01.Entry_1_3_1_Products


