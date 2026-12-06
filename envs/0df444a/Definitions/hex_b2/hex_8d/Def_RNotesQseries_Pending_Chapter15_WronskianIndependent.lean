-- Prove2me | Definitions.hex_b2.hex_8d.Def_RNotesQseries_Pending_Chapter15_WronskianIndependent
-- name    : RNotesQseries_Pending_Chapter15_WronskianIndependent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:37:48.668182+00:00
-- url     : https://prove2.me/theorems/b28d45f6-af48-5bf3-a19a-32dfb455b3ee
-- title:
--   q-series library module Pending.Chapter15_WronskianIndependent (rnote support copy)
-- statement:
--   Support module `Pending.Chapter15_WronskianIndependent` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 305 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter15_WronskianIndependent of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_7e.hex_54.Def_RNotesQseries_Pending_Chapter15_FormalDeriv
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_e9.hex_69.Def_RNotesQseries_Pending_Chapter16_MBI_Proof
import Definitions.hex_54.hex_cf.Def_RNotesQseries_Pending_Chapter13_RRCF_RForm
import Definitions.hex_f4.hex_97.Def_RNotesQseries_Pending_Chapter10_TenthOrder
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 15 — independent Wronskian coefficient reduction

This file deliberately avoids importing `Chapter15_R_ODE` and any theorem
depending on `chan_theorem_11_7`.  The remaining open mathematical point is the
all-degree finite double-sum identity between the pentagonal Wronskian
coefficients and the Jacobi-cube Cauchy-square coefficients.
-/

namespace RNotesQseries
namespace Pending
namespace Ch15WronskianIndependent

open Filter
open PowerSeries
open scoped Topology PowerSeries PowerSeries.WithPiTopology
open RNotesQseries.PartIV.Ch19
open RNotesQseries.Pending.Ch15FormalDeriv
open RNotesQseries.Pending.Ch16MBIProof
open RNotesQseries.Pending.Ch13RRCF
open RNotesQseries.Pending.Ch10TenthOrder
open RNotesQseries.Pending.JacobiCubeAnalyticToFormal
open RNotesQseries.Pending.JTPFormalPSPentagonal

/-! ## Quintuple-product logarithmic-derivative route scaffolding -/

/-- Chapter-15 shorthand for the pentagonal `0,1,4` product/series. -/
noncomputable abbrev P014 : ℚ⟦X⟧ :=
  pentagonal014SeriesPS ℚ

/-- Chapter-15 shorthand for the pentagonal `0,2,3` product/series. -/
noncomputable abbrev P023 : ℚ⟦X⟧ :=
  pentagonal023SeriesPS ℚ

/-- Product-side shorthand for `(q,q^4,q^5;q^5)_∞`. -/
noncomputable abbrev P014_product : ℚ⟦X⟧ :=
  pentagonalProduct014PS ℚ

/-- Product-side shorthand for `(q^2,q^3,q^5;q^5)_∞`. -/
noncomputable abbrev P023_product : ℚ⟦X⟧ :=
  pentagonalProduct023PS ℚ

/-- Chapter-15 shorthand for `(X^5; X^5)_∞ = expand 5 (X; X)_∞`. -/
noncomputable abbrev expandFiveQpochRat : ℚ⟦X⟧ :=
  PowerSeries.expand 5 (by decide) (qPochInfPS ℚ)

/-- The formal logarithmic theta derivative `Theta(f) / f`. -/
noncomputable abbrev thetaLog (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  thetaDlog f

/-- The logarithmic factor predicted by the quintuple-product route. -/
noncomputable abbrev quintupleLogFactor : ℚ⟦X⟧ :=
  (1 : ℚ⟦X⟧) + (5 : ℚ⟦X⟧) * (thetaLog P014 - thetaLog P023)

/-- Chan's residue-class Lambert side, written through AP divisor-sigma
series and without importing `Chapter15_R_ODE`. -/
noncomputable abbrev apSigmaLambertFactor : ℚ⟦X⟧ :=
  1 + (5 : ℚ⟦X⟧) *
    ((apDivisorSigmaPS ℚ 2 5 + apDivisorSigmaPS ℚ 3 5) -
      (apDivisorSigmaPS ℚ 1 5 + apDivisorSigmaPS ℚ 4 5))











/-- The product-side and bilateral-series versions of `P014` agree over `ℚ`. -/
theorem P014_product_eq_P014 :
    P014_product = P014 := by
  simp [P014_product, P014, pentagonalProduct014PS_eq_pentagonal014SeriesPS_rat]

/-- The product-side and bilateral-series versions of `P023` agree over `ℚ`. -/
theorem P023_product_eq_P023 :
    P023_product = P023 := by
  simp [P023_product, P023, pentagonalProduct023PS_eq_pentagonal023SeriesPS_rat]















/-- The product split needed for the quintuple-product logarithmic-derivative
route: the two pentagonal factors cover the five residue classes, with the
`0 mod 5` class appearing as `expand 5 qPochInfPS`. -/
theorem P014_mul_P023_eq_qPochInfPS_mul_expand_five_qPochInfPS :
    P014 * P023 =
      qPochInfPS ℚ * PowerSeries.expand 5 (by decide) (qPochInfPS ℚ) := by
  simpa [P014, P023] using
    pentagonal014Series_mul_pentagonal023Series_eq_qPochInfPS_mul_expand_five_qPochInfPS_rat

/-- `P014` has nonzero constant coefficient, so its formal inverse is genuine. -/
theorem constantCoeff_P014_ne_zero :
    PowerSeries.constantCoeff P014 ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [P014, coeff_zero_pentagonal014SeriesPS_rat]
  exact one_ne_zero

/-- `P023` has nonzero constant coefficient, so its formal inverse is genuine. -/
theorem constantCoeff_P023_ne_zero :
    PowerSeries.constantCoeff P023 ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [P023, coeff_zero_pentagonal023SeriesPS_rat]
  exact one_ne_zero

/-- `expand 5 (qPochInfPS ℚ)` has nonzero constant coefficient. -/
theorem constantCoeff_expandFiveQpochRat_ne_zero :
    PowerSeries.constantCoeff expandFiveQpochRat ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [expandFiveQpochRat, PowerSeries.coeff_expand]
  simp [coeff_zero_qPochInfPS]

/-- The expanded `q`-Pochhammer factor `(X^5; X^5)_∞` is a unit. -/
theorem isUnit_expandFiveQpochRat : IsUnit expandFiveQpochRat := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [expandFiveQpochRat, PowerSeries.coeff_expand]
  simp [coeff_zero_qPochInfPS]















/-- The pentagonal product `P014 * P023` is a unit. -/
theorem isUnit_P014_mul_P023 : IsUnit (P014 * P023) := by
  rw [P014_mul_P023_eq_qPochInfPS_mul_expand_five_qPochInfPS]
  exact (isUnit_qPochInfPS ℚ).mul isUnit_expandFiveQpochRat

/-- Multiplying the proposed quintuple-product logarithmic derivative by
`P014 * P023` gives the pentagonal Wronskian numerator. -/
theorem quintuple_log_derivative_lhs_mul_P014_P023 :
    ((1 : ℚ⟦X⟧) + (5 : ℚ⟦X⟧) * (thetaLog P014 - thetaLog P023)) *
        (P014 * P023) =
      P014 * P023 +
        (5 : ℚ⟦X⟧) * (P023 * thetaOp P014 - P014 * thetaOp P023) := by
  unfold thetaLog thetaDlog
  have hAinv : P014⁻¹ * P014 = 1 := by
    rw [mul_comm, PowerSeries.mul_inv_cancel P014 constantCoeff_P014_ne_zero]
  have hBinv : P023⁻¹ * P023 = 1 := by
    rw [mul_comm, PowerSeries.mul_inv_cancel P023 constantCoeff_P023_ne_zero]
  calc
    ((1 : ℚ⟦X⟧) +
        (5 : ℚ⟦X⟧) * (thetaOp P014 * P014⁻¹ - thetaOp P023 * P023⁻¹)) *
        (P014 * P023)
        = P014 * P023 + (5 : ℚ⟦X⟧) *
          ((thetaOp P014 * P014⁻¹) * (P014 * P023) -
            (thetaOp P023 * P023⁻¹) * (P014 * P023)) := by
            ring
    _ = P014 * P023 +
        (5 : ℚ⟦X⟧) * (P023 * thetaOp P014 - P014 * thetaOp P023) := by
      have hAterm :
          (thetaOp P014 * P014⁻¹) * (P014 * P023) =
            P023 * thetaOp P014 := by
        calc
          (thetaOp P014 * P014⁻¹) * (P014 * P023)
              = thetaOp P014 * (P014⁻¹ * P014) * P023 := by ring
          _ = thetaOp P014 * 1 * P023 := by rw [hAinv]
          _ = P023 * thetaOp P014 := by ring
      have hBterm :
          (thetaOp P023 * P023⁻¹) * (P014 * P023) =
            P014 * thetaOp P023 := by
        calc
          (thetaOp P023 * P023⁻¹) * (P014 * P023)
              = thetaOp P023 * (P023⁻¹ * P023) * P014 := by ring
          _ = thetaOp P023 * 1 * P014 := by rw [hBinv]
          _ = P014 * thetaOp P023 := by ring
      rw [hAterm, hBterm]

/-- Multiplying `(X; X)_∞^5 / (X^5; X^5)_∞` by `P014 * P023`
collapses to `(X; X)_∞^6`. -/
theorem quintuple_log_derivative_rhs_mul_P014_P023 :
    ((qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) * (P014 * P023) =
      (qPochInfPS ℚ) ^ 6 := by
  have hE5inv : expandFiveQpochRat⁻¹ * expandFiveQpochRat = 1 := by
    rw [mul_comm,
      PowerSeries.mul_inv_cancel expandFiveQpochRat constantCoeff_expandFiveQpochRat_ne_zero]
  rw [P014_mul_P023_eq_qPochInfPS_mul_expand_five_qPochInfPS]
  change ((qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) *
      (qPochInfPS ℚ * expandFiveQpochRat) = (qPochInfPS ℚ) ^ 6
  calc
    ((qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) *
        (qPochInfPS ℚ * expandFiveQpochRat)
        = (qPochInfPS ℚ) ^ 6 * (expandFiveQpochRat⁻¹ * expandFiveQpochRat) := by
            ring
    _ = (qPochInfPS ℚ) ^ 6 * 1 := by rw [hE5inv]
    _ = (qPochInfPS ℚ) ^ 6 := by ring



/-- Conversely, after multiplying by the unit `P014 * P023`, the Wronskian
identity is algebraically equivalent to the quintuple-product logarithmic
derivative identity. -/
theorem quintupleProduct_log_derivative_identity_of_wronskian
    (hw :
      P014 * P023 +
          (5 : ℚ⟦X⟧) * (P023 * thetaOp P014 - P014 * thetaOp P023) =
        (qPochInfPS ℚ) ^ 6) :
    (1 : ℚ⟦X⟧) + (5 : ℚ⟦X⟧) * (thetaLog P014 - thetaLog P023) =
      (qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹ := by
  apply isUnit_P014_mul_P023.mul_left_inj.mp
  rw [quintuple_log_derivative_lhs_mul_P014_P023,
    quintuple_log_derivative_rhs_mul_P014_P023]
  exact hw

/-- Constant coefficient of a mod-5 AP product is nonzero. -/
theorem constantCoeff_qPochAPPS_five_ne_zero (r : ℕ) (hr : 0 < r) :
    PowerSeries.constantCoeff (qPochAPPS ℚ r 5) ≠ 0 := by
  rw [constantCoeff_qPochAPPS_rat r 5 hr (by norm_num)]
  exact one_ne_zero

/-- Logarithmic theta derivative of a mod-5 AP product. -/
theorem thetaLog_qPochAPPS_five (r : ℕ) (hr : 0 < r) :
    thetaLog (qPochAPPS ℚ r 5) =
      -apDivisorSigmaPS ℚ r 5 := by
  unfold thetaLog thetaDlog
  rw [thetaOp_qPochAPPS_rat r 5 hr (by norm_num)]
  have hcancel :
      (qPochAPPS ℚ r 5)⁻¹ * qPochAPPS ℚ r 5 = 1 := by
    rw [mul_comm, PowerSeries.mul_inv_cancel _ (constantCoeff_qPochAPPS_five_ne_zero r hr)]
  calc
    (-(qPochAPPS ℚ r 5) * apDivisorSigmaPS ℚ r 5) *
        (qPochAPPS ℚ r 5)⁻¹
        = -(apDivisorSigmaPS ℚ r 5) *
            ((qPochAPPS ℚ r 5)⁻¹ * qPochAPPS ℚ r 5) := by ring
    _ = -apDivisorSigmaPS ℚ r 5 := by
        rw [hcancel]
        ring

/-- Logarithmic theta derivative of the `0,1,4` pentagonal factor. -/
theorem thetaLog_P014_eq_neg_apSigmas :
    thetaLog P014 =
      -(apDivisorSigmaPS ℚ 1 5 + apDivisorSigmaPS ℚ 4 5 + apDivisorSigmaPS ℚ 5 5) := by
  have h1 : PowerSeries.constantCoeff (qPochAPPS ℚ 1 5) ≠ 0 :=
    constantCoeff_qPochAPPS_five_ne_zero 1 (by norm_num)
  have h4 : PowerSeries.constantCoeff (qPochAPPS ℚ 4 5) ≠ 0 :=
    constantCoeff_qPochAPPS_five_ne_zero 4 (by norm_num)
  have h5 : PowerSeries.constantCoeff (qPochAPPS ℚ 5 5) ≠ 0 :=
    constantCoeff_qPochAPPS_five_ne_zero 5 (by norm_num)
  have h14 : PowerSeries.constantCoeff (qPochAPPS ℚ 1 5 * qPochAPPS ℚ 4 5) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h1 h4
  rw [← P014_product_eq_P014]
  unfold P014_product pentagonalProduct014PS
  unfold thetaLog
  rw [thetaDlog_mul (qPochAPPS ℚ 1 5 * qPochAPPS ℚ 4 5) (qPochAPPS ℚ 5 5)
      h14 h5,
    thetaDlog_mul (qPochAPPS ℚ 1 5) (qPochAPPS ℚ 4 5) h1 h4]
  change
    thetaLog (qPochAPPS ℚ 1 5) + thetaLog (qPochAPPS ℚ 4 5) +
        thetaLog (qPochAPPS ℚ 5 5) =
      -(apDivisorSigmaPS ℚ 1 5 + apDivisorSigmaPS ℚ 4 5 + apDivisorSigmaPS ℚ 5 5)
  rw [thetaLog_qPochAPPS_five 1 (by norm_num),
    thetaLog_qPochAPPS_five 4 (by norm_num),
    thetaLog_qPochAPPS_five 5 (by norm_num)]
  ring

/-- Logarithmic theta derivative of the `0,2,3` pentagonal factor. -/
theorem thetaLog_P023_eq_neg_apSigmas :
    thetaLog P023 =
      -(apDivisorSigmaPS ℚ 2 5 + apDivisorSigmaPS ℚ 3 5 + apDivisorSigmaPS ℚ 5 5) := by
  have h2 : PowerSeries.constantCoeff (qPochAPPS ℚ 2 5) ≠ 0 :=
    constantCoeff_qPochAPPS_five_ne_zero 2 (by norm_num)
  have h3 : PowerSeries.constantCoeff (qPochAPPS ℚ 3 5) ≠ 0 :=
    constantCoeff_qPochAPPS_five_ne_zero 3 (by norm_num)
  have h5 : PowerSeries.constantCoeff (qPochAPPS ℚ 5 5) ≠ 0 :=
    constantCoeff_qPochAPPS_five_ne_zero 5 (by norm_num)
  have h23 : PowerSeries.constantCoeff (qPochAPPS ℚ 2 5 * qPochAPPS ℚ 3 5) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h2 h3
  rw [← P023_product_eq_P023]
  unfold P023_product pentagonalProduct023PS
  unfold thetaLog
  rw [thetaDlog_mul (qPochAPPS ℚ 2 5 * qPochAPPS ℚ 3 5) (qPochAPPS ℚ 5 5)
      h23 h5,
    thetaDlog_mul (qPochAPPS ℚ 2 5) (qPochAPPS ℚ 3 5) h2 h3]
  change
    thetaLog (qPochAPPS ℚ 2 5) + thetaLog (qPochAPPS ℚ 3 5) +
        thetaLog (qPochAPPS ℚ 5 5) =
      -(apDivisorSigmaPS ℚ 2 5 + apDivisorSigmaPS ℚ 3 5 + apDivisorSigmaPS ℚ 5 5)
  rw [thetaLog_qPochAPPS_five 2 (by norm_num),
    thetaLog_qPochAPPS_five 3 (by norm_num),
    thetaLog_qPochAPPS_five 5 (by norm_num)]
  ring

/-- The quintuple-product logarithmic factor is exactly Chan's residue-class
Lambert-series side.  The common `(q^5;q^5)_∞` logarithmic derivative cancels. -/
theorem quintuple_log_factor_eq_one_plus_apSigmas :
    (1 : ℚ⟦X⟧) + (5 : ℚ⟦X⟧) * (thetaLog P014 - thetaLog P023) =
      1 + (5 : ℚ⟦X⟧) *
        ((apDivisorSigmaPS ℚ 2 5 + apDivisorSigmaPS ℚ 3 5) -
          (apDivisorSigmaPS ℚ 1 5 + apDivisorSigmaPS ℚ 4 5)) := by
  rw [thetaLog_P014_eq_neg_apSigmas, thetaLog_P023_eq_neg_apSigmas]
  ring

/-- Abbreviated form of the logarithmic-factor/AP-sigma identification. -/
theorem quintupleLogFactor_eq_apSigmaLambertFactor :
    quintupleLogFactor = apSigmaLambertFactor := by
  simpa [quintupleLogFactor, apSigmaLambertFactor] using
    quintuple_log_factor_eq_one_plus_apSigmas



/-- In abbreviated form, the quintuple logarithmic target is equivalent to the
AP-sigma eta-quotient identity. -/
theorem quintupleLogFactor_eq_etaQuotient_iff_apSigmaLambertFactor :
    (quintupleLogFactor =
        (qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) ↔
      (apSigmaLambertFactor =
        (qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) := by
  rw [quintupleLogFactor_eq_apSigmaLambertFactor]

/-- Divided and multiplied forms of the AP-sigma eta-quotient identity are
equivalent because `(X^5;X^5)_∞` is a unit. -/
theorem apSigmaLambertFactor_eq_etaQuotient_iff_mul_expandFive :
    (apSigmaLambertFactor =
        (qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) ↔
      (apSigmaLambertFactor * expandFiveQpochRat = (qPochInfPS ℚ) ^ 5) := by
  constructor
  · intro h
    rw [h, mul_assoc, PowerSeries.inv_mul_cancel _ constantCoeff_expandFiveQpochRat_ne_zero]
    ring_nf
  · intro h
    apply isUnit_expandFiveQpochRat.mul_left_inj.mp
    calc
      apSigmaLambertFactor * expandFiveQpochRat =
          (qPochInfPS ℚ) ^ 5 := h
      _ = (qPochInfPS ℚ) ^ 5 * 1 := by ring
      _ = (qPochInfPS ℚ) ^ 5 * (expandFiveQpochRat⁻¹ * expandFiveQpochRat) := by
          rw [PowerSeries.inv_mul_cancel _ constantCoeff_expandFiveQpochRat_ne_zero]
      _ = ((qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹) * expandFiveQpochRat := by
          ring







/-! ### Executable coefficient model for the cleared logarithmic target -/

/-- Integer coefficient model for the AP divisor-sigma series agrees with the
formal rational power-series coefficient. -/
theorem coeff_apDivisorSigmaPS_rat_eq_coeffZ (r m n : ℕ) :
    (apDivisorSigmaPS ℚ r m).coeff n = (apDivisorSigmaCoeffZ r m n : ℚ) := by
  unfold apDivisorSigmaCoeffZ
  rw [coeff_apDivisorSigmaPS, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  by_cases h : r + m * k ∣ n ∧ 0 < n <;> simp [h]

/-- Integer coefficients of the AP-sigma Lambert factor
`1 + 5*((Σ₂+Σ₃)-(Σ₁+Σ₄))`. -/
def apSigmaLambertCoeffZ (n : ℕ) : ℤ :=
  if n = 0 then 1
  else 5 *
    ((apDivisorSigmaCoeffZ 2 5 n + apDivisorSigmaCoeffZ 3 5 n) -
      (apDivisorSigmaCoeffZ 1 5 n + apDivisorSigmaCoeffZ 4 5 n))

/-- The AP-sigma Lambert factor has the advertised executable integer
coefficient model. -/
theorem coeff_apSigmaLambertFactor (n : ℕ) :
    apSigmaLambertFactor.coeff n = (apSigmaLambertCoeffZ n : ℚ) := by
  by_cases hn : n = 0
  · subst n
    simp [apSigmaLambertFactor, apSigmaLambertCoeffZ]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    unfold apSigmaLambertFactor apSigmaLambertCoeffZ
    rw [if_neg hn]
    change
      (1 + PowerSeries.C (5 : ℚ) *
        ((apDivisorSigmaPS ℚ 2 5 + apDivisorSigmaPS ℚ 3 5) -
          (apDivisorSigmaPS ℚ 1 5 + apDivisorSigmaPS ℚ 4 5))).coeff n =
        ((5 *
          ((apDivisorSigmaCoeffZ 2 5 n + apDivisorSigmaCoeffZ 3 5 n) -
            (apDivisorSigmaCoeffZ 1 5 n + apDivisorSigmaCoeffZ 4 5 n)) : ℤ) : ℚ)
    rw [map_add, PowerSeries.coeff_one, if_neg hn, PowerSeries.coeff_C_mul]
    rw [map_sub, map_add, map_add]
    rw [coeff_apDivisorSigmaPS_rat_eq_coeffZ,
      coeff_apDivisorSigmaPS_rat_eq_coeffZ,
      coeff_apDivisorSigmaPS_rat_eq_coeffZ,
      coeff_apDivisorSigmaPS_rat_eq_coeffZ]
    push_cast
    ring

























/-! ### Direct coefficient model for the eta-quotient side -/









set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-! ### Prime-power local Eisenstein structure -/

































/-! ### Theta-log recurrence form of the eta-quotient gap -/





































































@[simp] theorem coeff_zero_apSigmaLambertFactor :
    apSigmaLambertFactor.coeff 0 = 1 := by
  rw [coeff_apSigmaLambertFactor]
  norm_num [apSigmaLambertCoeffZ]

@[simp] theorem coeff_zero_qPochPowFive :
    ((qPochInfPS ℚ) ^ 5).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [coeff_zero_qPochInfPS]
  norm_num





/-! ## Gaussian-integer scaffolding for the 5-string proof -/

abbrev GaussianInt := ℤ × ℤ

/-- Multiplication in `ℤ[i]`, represented as pairs. -/
def gaussMul (z w : GaussianInt) : GaussianInt :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Complex conjugation in `ℤ[i]`. -/
def gaussConj (z : GaussianInt) : GaussianInt :=
  (z.1, -z.2)

/-- Norm squared `a^2 + b^2` on `ℤ[i]`. -/
def gaussNormSq (z : GaussianInt) : ℤ :=
  z.1 ^ 2 + z.2 ^ 2

def pi5 : GaussianInt := (1, 2)

def piBar5 : GaussianInt := (1, -2)









/-- Multiplication by the four units `1,i,-1,-i`. -/
def gaussUnitRotate (i : Fin 4) (z : GaussianInt) : GaussianInt :=
  match i.1 with
  | 0 => z
  | 1 => (-z.2, z.1)
  | 2 => (-z.1, -z.2)
  | _ => (z.2, -z.1)

/-- `(-1)^(a+1)`, expressed by parity. -/
def gaussEps (a : ℤ) : ℤ :=
  if a % 2 = 0 then -1 else 1

/-- Jacobi-side representation weight. -/
def gaussH (z : GaussianInt) : ℤ :=
  gaussEps z.1 * (z.1 ^ 2 - z.2 ^ 2)

/-- Parity sign for an integer quotient. -/
def paritySign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

/-- Wronskian-side weight attached to one rotated `(R,S)` pair.  The condition
`x ≡ 2 (mod 5)` is the congruence `x = 10m - 3` from the blueprint, with
`x = R - 2S`, `y = 2R + S`. -/
def wronskianRSWeight (R S : ℤ) : ℤ :=
  let x := R - 2 * S
  let y := 2 * R + S
  if x % 5 = 2 then
    paritySign ((x + y + 4) / 10) * ((x ^ 2 - y ^ 2) / 8)
  else
    0

/-- Wronskian-side representation weight, summing over the four unit rotations
of `(R,S) = (A-B,A+B)`. -/
def gaussK (z : GaussianInt) : ℤ :=
  ∑ i : Fin 4,
    let RS := gaussUnitRotate i (z.1 - z.2, z.1 + z.2)
    wronskianRSWeight RS.1 RS.2





theorem gaussNormSq_mul (z w : GaussianInt) :
    gaussNormSq (gaussMul z w) = gaussNormSq z * gaussNormSq w := by
  unfold gaussNormSq gaussMul
  ring

theorem gaussMul_assoc (z w u : GaussianInt) :
    gaussMul (gaussMul z w) u = gaussMul z (gaussMul w u) := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  rcases u with ⟨e, f⟩
  ext
  · simp [gaussMul]
    ring
  · simp [gaussMul]
    ring

@[simp] theorem gaussNormSq_pi5 : gaussNormSq pi5 = 5 := by
  norm_num [gaussNormSq, pi5]

@[simp] theorem gaussNormSq_piBar5 : gaussNormSq piBar5 = 5 := by
  norm_num [gaussNormSq, piBar5]

@[simp] theorem gaussMul_pi5_piBar5 : gaussMul pi5 piBar5 = (5, 0) := by
  norm_num [gaussMul, pi5, piBar5]













@[simp] theorem gaussEps_neg (a : ℤ) : gaussEps (-a) = gaussEps a := by
  unfold gaussEps
  by_cases h : a % 2 = 0
  · have hneg : (-a) % 2 = 0 := by omega
    simp [h, hneg]
  · have hneg : (-a) % 2 ≠ 0 := by omega
    simp [h]









/-- Local simplification of a selected Wronskian `(R,S)` term. -/
theorem wronskianRSWeight_of_selector {R S : ℤ}
    (h : (R - 2 * S) % 5 = 2) :
    wronskianRSWeight R S =
      paritySign (((R - 2 * S) + (2 * R + S) + 4) / 10) *
        ((((R - 2 * S) ^ 2) - ((2 * R + S) ^ 2)) / 8) := by
  simp [wronskianRSWeight, h]

/-- Local simplification of an unselected Wronskian `(R,S)` term. -/
theorem wronskianRSWeight_of_not_selector {R S : ℤ}
    (h : (R - 2 * S) % 5 ≠ 2) :
    wronskianRSWeight R S = 0 := by
  simp [wronskianRSWeight, h]

/-- The four Wronskian rotations of `(R,S)=(a-b,a+b)` in explicit form. -/
theorem gaussK_explicit (a b : ℤ) :
    gaussK (a,b) =
      wronskianRSWeight (a - b) (a + b) +
      wronskianRSWeight (-(a + b)) (a - b) +
      wronskianRSWeight (-(a - b)) (-(a + b)) +
      wronskianRSWeight (a + b) (-(a - b)) := by
  unfold gaussK
  rw [Fin.sum_univ_four]
  simp [gaussUnitRotate]

theorem wronskianRSWeight_rot0_of_selector {a b : ℤ}
    (h : (-a - 3 * b) % 5 = 2) :
    wronskianRSWeight (a - b) (a + b) =
      paritySign ((2 * a - 4 * b + 4) / 10) *
        (((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) / 8) := by
  rw [wronskianRSWeight_of_selector]
  · ring_nf
  · have hx : ((a - b) - 2 * (a + b)) % 5 = (-a - 3 * b) % 5 := by omega
    rw [hx]
    exact h

theorem wronskianRSWeight_rot0_of_not_selector {a b : ℤ}
    (h : (-a - 3 * b) % 5 ≠ 2) :
    wronskianRSWeight (a - b) (a + b) = 0 := by
  apply wronskianRSWeight_of_not_selector
  have hx : ((a - b) - 2 * (a + b)) % 5 = (-a - 3 * b) % 5 := by omega
  rw [hx]
  exact h

theorem wronskianRSWeight_rot1_of_selector {a b : ℤ}
    (h : (-3 * a + b) % 5 = 2) :
    wronskianRSWeight (-(a + b)) (a - b) =
      paritySign ((-4 * a - 2 * b + 4) / 10) *
        (((-3 * a + b) ^ 2 - (-a - 3 * b) ^ 2) / 8) := by
  rw [wronskianRSWeight_of_selector]
  · ring_nf
  · have hx : ((-(a + b)) - 2 * (a - b)) % 5 = (-3 * a + b) % 5 := by omega
    rw [hx]
    exact h

theorem wronskianRSWeight_rot1_of_not_selector {a b : ℤ}
    (h : (-3 * a + b) % 5 ≠ 2) :
    wronskianRSWeight (-(a + b)) (a - b) = 0 := by
  apply wronskianRSWeight_of_not_selector
  have hx : ((-(a + b)) - 2 * (a - b)) % 5 = (-3 * a + b) % 5 := by omega
  rw [hx]
  exact h

theorem wronskianRSWeight_rot2_of_selector {a b : ℤ}
    (h : (a + 3 * b) % 5 = 2) :
    wronskianRSWeight (-(a - b)) (-(a + b)) =
      paritySign ((-2 * a + 4 * b + 4) / 10) *
        (((a + 3 * b) ^ 2 - (-3 * a + b) ^ 2) / 8) := by
  rw [wronskianRSWeight_of_selector]
  · ring_nf
  · have hx : ((-(a - b)) - 2 * (-(a + b))) % 5 = (a + 3 * b) % 5 := by omega
    rw [hx]
    exact h

theorem wronskianRSWeight_rot2_of_not_selector {a b : ℤ}
    (h : (a + 3 * b) % 5 ≠ 2) :
    wronskianRSWeight (-(a - b)) (-(a + b)) = 0 := by
  apply wronskianRSWeight_of_not_selector
  have hx : ((-(a - b)) - 2 * (-(a + b))) % 5 = (a + 3 * b) % 5 := by omega
  rw [hx]
  exact h

theorem wronskianRSWeight_rot3_of_selector {a b : ℤ}
    (h : (3 * a - b) % 5 = 2) :
    wronskianRSWeight (a + b) (-(a - b)) =
      paritySign ((4 * a + 2 * b + 4) / 10) *
        (((3 * a - b) ^ 2 - (a + 3 * b) ^ 2) / 8) := by
  rw [wronskianRSWeight_of_selector]
  · ring_nf
  · have hx : ((a + b) - 2 * (-(a - b))) % 5 = (3 * a - b) % 5 := by omega
    rw [hx]
    exact h

theorem wronskianRSWeight_rot3_of_not_selector {a b : ℤ}
    (h : (3 * a - b) % 5 ≠ 2) :
    wronskianRSWeight (a + b) (-(a - b)) = 0 := by
  apply wronskianRSWeight_of_not_selector
  have hx : ((a + b) - 2 * (-(a - b))) % 5 = (3 * a - b) % 5 := by omega
  rw [hx]
  exact h



theorem gaussEps_opposite_of_norm_odd {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    gaussEps b = -gaussEps a := by
  let qa := a / 2
  let qb := b / 2
  let ra := a % 2
  let rb := b % 2
  have hra_nonneg : 0 ≤ ra := by
    exact Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0)
  have hra_lt : ra < 2 := by
    exact Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2)
  have hrb_nonneg : 0 ≤ rb := by
    exact Int.emod_nonneg b (by norm_num : (2 : ℤ) ≠ 0)
  have hrb_lt : rb < 2 := by
    exact Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 2)
  have ha : a = 2 * qa + ra := by
    calc
      a = 2 * (a / 2) + a % 2 := by rw [Int.mul_ediv_add_emod]
      _ = 2 * qa + ra := by rfl
  have hb : b = 2 * qb + rb := by
    calc
      b = 2 * (b / 2) + b % 2 := by rw [Int.mul_ediv_add_emod]
      _ = 2 * qb + rb := by rfl
  rw [ha, hb] at hodd ⊢
  interval_cases ra <;> interval_cases rb <;> simp [gaussEps] at hodd ⊢
  all_goals try ring_nf at hodd
  all_goals omega

def wronskianCore (a b : ℤ) : ℤ :=
  (((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) / 8)

theorem wronskianCore_num_dvd_eight_of_norm_odd {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    8 ∣ ((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) := by
  let qa := a / 2
  let qb := b / 2
  let ra := a % 2
  let rb := b % 2
  have hra_nonneg : 0 ≤ ra := by
    exact Int.emod_nonneg a (by norm_num : (2 : ℤ) ≠ 0)
  have hra_lt : ra < 2 := by
    exact Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 2)
  have hrb_nonneg : 0 ≤ rb := by
    exact Int.emod_nonneg b (by norm_num : (2 : ℤ) ≠ 0)
  have hrb_lt : rb < 2 := by
    exact Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 2)
  have ha : a = 2 * qa + ra := by
    calc
      a = 2 * (a / 2) + a % 2 := by rw [Int.mul_ediv_add_emod]
      _ = 2 * qa + ra := by rfl
  have hb : b = 2 * qb + rb := by
    calc
      b = 2 * (b / 2) + b % 2 := by rw [Int.mul_ediv_add_emod]
      _ = 2 * qb + rb := by rfl
  rw [ha, hb] at hodd ⊢
  interval_cases ra <;> interval_cases rb
  · ring_nf at hodd
    omega
  · use -4 * qa ^ 2 + 6 * qa * qb + 3 * qa + 4 * qb ^ 2 + 4 * qb + 1
    ring_nf
  · use -4 * qa ^ 2 - 4 * qa - 1 + 6 * qa * qb + 3 * qb + 4 * qb ^ 2
    ring_nf
  · ring_nf at hodd
    omega

theorem wronskianCore_row1 {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    (((-3 * a + b) ^ 2 - (-a - 3 * b) ^ 2) / 8) =
      -wronskianCore a b := by
  have hdiv : 8 ∣ ((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) :=
    wronskianCore_num_dvd_eight_of_norm_odd (a := a) (b := b) hodd
  unfold wronskianCore
  rw [show ((-3 * a + b) ^ 2 - (-a - 3 * b) ^ 2) =
      -((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) by ring]
  exact Int.neg_ediv_of_dvd hdiv

theorem wronskianCore_row2 (a b : ℤ) :
    (((a + 3 * b) ^ 2 - (-3 * a + b) ^ 2) / 8) =
      wronskianCore a b := by
  unfold wronskianCore
  ring_nf

theorem wronskianCore_row3 {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    (((3 * a - b) ^ 2 - (a + 3 * b) ^ 2) / 8) =
      -wronskianCore a b := by
  have hdiv : 8 ∣ ((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) :=
    wronskianCore_num_dvd_eight_of_norm_odd (a := a) (b := b) hodd
  unfold wronskianCore
  rw [show ((3 * a - b) ^ 2 - (a + 3 * b) ^ 2) =
      -((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) by ring]
  exact Int.neg_ediv_of_dvd hdiv

theorem paritySign_rot0_of_selector {a b : ℤ}
    (h : (-a - 3 * b) % 5 = 2) :
    paritySign ((2 * a - 4 * b + 4) / 10) = -gaussEps a := by
  unfold gaussEps paritySign
  by_cases ha : a % 2 = 0
  · simp [ha]
    omega
  · simp [ha]
    omega

theorem paritySign_rot1_of_selector {a b : ℤ}
    (h : (-3 * a + b) % 5 = 2)
    (hopp : gaussEps b = -gaussEps a) :
    paritySign ((-4 * a - 2 * b + 4) / 10) = gaussEps a := by
  unfold gaussEps at hopp ⊢
  unfold paritySign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simp [ha, hb] at hopp
  · simp [ha]
    omega
  · simp [ha]
    omega
  · simp [ha, hb] at hopp

theorem paritySign_rot2_of_selector {a b : ℤ}
    (h : (a + 3 * b) % 5 = 2) :
    paritySign ((-2 * a + 4 * b + 4) / 10) = -gaussEps a := by
  unfold gaussEps paritySign
  by_cases ha : a % 2 = 0
  · simp [ha]
    omega
  · simp [ha]
    omega

theorem paritySign_rot3_of_selector {a b : ℤ}
    (h : (3 * a - b) % 5 = 2)
    (hopp : gaussEps b = -gaussEps a) :
    paritySign ((4 * a + 2 * b + 4) / 10) = gaussEps a := by
  unfold gaussEps at hopp ⊢
  unfold paritySign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simp [ha, hb] at hopp
  · simp [ha]
    omega
  · simp [ha]
    omega
  · simp [ha, hb] at hopp

theorem gaussK_of_rot0_selector {a b : ℤ}
    (h0 : (-a - 3 * b) % 5 = 2) :
    gaussK (a,b) =
      paritySign ((2 * a - 4 * b + 4) / 10) *
        (((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2) / 8) := by
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_selector h0]
  rw [wronskianRSWeight_rot1_of_not_selector]
  · rw [wronskianRSWeight_rot2_of_not_selector]
    · rw [wronskianRSWeight_rot3_of_not_selector]
      · ring
      · omega
    · omega
  · omega

theorem gaussK_of_rot1_selector {a b : ℤ}
    (h1 : (-3 * a + b) % 5 = 2) :
    gaussK (a,b) =
      paritySign ((-4 * a - 2 * b + 4) / 10) *
        (((-3 * a + b) ^ 2 - (-a - 3 * b) ^ 2) / 8) := by
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_not_selector]
  · rw [wronskianRSWeight_rot1_of_selector h1]
    rw [wronskianRSWeight_rot2_of_not_selector]
    · rw [wronskianRSWeight_rot3_of_not_selector]
      · ring
      · omega
    · omega
  · omega

theorem gaussK_of_rot2_selector {a b : ℤ}
    (h2 : (a + 3 * b) % 5 = 2) :
    gaussK (a,b) =
      paritySign ((-2 * a + 4 * b + 4) / 10) *
        (((a + 3 * b) ^ 2 - (-3 * a + b) ^ 2) / 8) := by
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_not_selector]
  · rw [wronskianRSWeight_rot1_of_not_selector]
    · rw [wronskianRSWeight_rot2_of_selector h2]
      rw [wronskianRSWeight_rot3_of_not_selector]
      · ring
      · omega
    · omega
  · omega

theorem gaussK_of_rot3_selector {a b : ℤ}
    (h3 : (3 * a - b) % 5 = 2) :
    gaussK (a,b) =
      paritySign ((4 * a + 2 * b + 4) / 10) *
        (((3 * a - b) ^ 2 - (a + 3 * b) ^ 2) / 8) := by
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_not_selector]
  · rw [wronskianRSWeight_rot1_of_not_selector]
    · rw [wronskianRSWeight_rot2_of_not_selector]
      · rw [wronskianRSWeight_rot3_of_selector h3]
        ring
      · omega
    · omega
  · omega

theorem gaussK_eq_zero_of_no_selector {a b : ℤ}
    (h0 : (-a - 3 * b) % 5 ≠ 2)
    (h1 : (-3 * a + b) % 5 ≠ 2)
    (h2 : (a + 3 * b) % 5 ≠ 2)
    (h3 : (3 * a - b) % 5 ≠ 2) :
    gaussK (a,b) = 0 := by
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_not_selector h0]
  rw [wronskianRSWeight_rot1_of_not_selector]
  · rw [wronskianRSWeight_rot2_of_not_selector]
    · rw [wronskianRSWeight_rot3_of_not_selector]
      · ring
      · exact h3
    · exact h2
  · exact h1

/-- If `5 ∤ a² + b²` then `5 ∤ a - 2b`, because
`a² + b² = (a - 2b)(a + 2b) + 5b²`.  Modulo `5` the four selector forms below are
`±(a - 2b)` and `±2(a - 2b)`, which run over all of `(ℤ/5)ˣ` once `a - 2b ≢ 0`; so this
reduces both selector lemmas to linear arithmetic (`omega`, one call per residue of
`a - 2b`). -/
theorem not_five_dvd_sub_two_mul_of_sq_add_sq (a b : ℤ)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    ¬ (5 : ℤ) ∣ a - 2 * b := by
  rintro ⟨k, hk⟩
  apply h5
  have h : a ^ 2 + b ^ 2 = 5 * (k * (a + 2 * b) + b ^ 2) := by
    rw [show a ^ 2 + b ^ 2 = (a - 2 * b) * (a + 2 * b) + 5 * b ^ 2 by ring, hk]
    ring
  rw [h]
  exact Int.mul_emod_right 5 _

theorem wronskianSelector_exists_int (a b : ℤ)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    (-a - 3 * b) % 5 = 2 ∨ (-3 * a + b) % 5 = 2 ∨
      (a + 3 * b) % 5 = 2 ∨ (3 * a - b) % 5 = 2 := by
  have hx := not_five_dvd_sub_two_mul_of_sq_add_sq a b h5
  clear h5
  have hr : (a - 2 * b) % 5 = 1 ∨ (a - 2 * b) % 5 = 2 ∨
      (a - 2 * b) % 5 = 3 ∨ (a - 2 * b) % 5 = 4 := by omega
  clear hx
  -- the forms are `-x, 2x, x, -2x` mod 5 with `x = a - 2b`
  rcases hr with hr | hr | hr | hr
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem pi5Selector_exists_int (a b : ℤ)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    (-(a - 2 * b) - 3 * (2 * a + b)) % 5 = 2 ∨
      (-3 * (a - 2 * b) + (2 * a + b)) % 5 = 2 ∨
      ((a - 2 * b) + 3 * (2 * a + b)) % 5 = 2 ∨
      (3 * (a - 2 * b) - (2 * a + b)) % 5 = 2 := by
  have hx := not_five_dvd_sub_two_mul_of_sq_add_sq a b h5
  clear h5
  have hr : (a - 2 * b) % 5 = 1 ∨ (a - 2 * b) % 5 = 2 ∨
      (a - 2 * b) % 5 = 3 ∨ (a - 2 * b) % 5 = 4 := by omega
  clear hx
  -- the forms are `3x, -x, 2x, x` mod 5 with `x = a - 2b`
  rcases hr with hr | hr | hr | hr
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

theorem gaussK_t0_core (a b : ℤ)
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    gaussK (a,b) = -gaussEps a * wronskianCore a b := by
  have hopp : gaussEps b = -gaussEps a := gaussEps_opposite_of_norm_odd hodd
  rcases wronskianSelector_exists_int a b h5 with h0 | h1 | h2 | h3
  · rw [gaussK_of_rot0_selector h0, paritySign_rot0_of_selector h0]
    unfold wronskianCore
    ring
  · rw [gaussK_of_rot1_selector h1, paritySign_rot1_of_selector h1 hopp,
      wronskianCore_row1 hodd]
    ring
  · rw [gaussK_of_rot2_selector h2, paritySign_rot2_of_selector h2,
      wronskianCore_row2]
  · rw [gaussK_of_rot3_selector h3, paritySign_rot3_of_selector h3 hopp,
      wronskianCore_row3 hodd]
    ring

theorem gaussK_eq_neg_eps_mul_core_of_selector {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1)
    (hsel : (-a - 3 * b) % 5 = 2 ∨ (-3 * a + b) % 5 = 2 ∨
      (a + 3 * b) % 5 = 2 ∨ (3 * a - b) % 5 = 2) :
    gaussK (a,b) = -gaussEps a * wronskianCore a b := by
  have hopp : gaussEps b = -gaussEps a := gaussEps_opposite_of_norm_odd hodd
  rcases hsel with h0 | h1 | h2 | h3
  · rw [gaussK_of_rot0_selector h0, paritySign_rot0_of_selector h0]
    unfold wronskianCore
    ring
  · rw [gaussK_of_rot1_selector h1, paritySign_rot1_of_selector h1 hopp,
      wronskianCore_row1 hodd]
    ring
  · rw [gaussK_of_rot2_selector h2, paritySign_rot2_of_selector h2,
      wronskianCore_row2]
  · rw [gaussK_of_rot3_selector h3, paritySign_rot3_of_selector h3 hopp,
      wronskianCore_row3 hodd]
    ring

theorem wronskianCore_add_conj_of_norm_odd {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    wronskianCore a b + wronskianCore a (-b) =
      -2 * (a ^ 2 - b ^ 2) := by
  let N : ℤ := ((-a - 3 * b) ^ 2 - (3 * a - b) ^ 2)
  let M : ℤ := ((-a - 3 * (-b)) ^ 2 - (3 * a - (-b)) ^ 2)
  have hNdiv : 8 ∣ N := by
    simpa [N] using wronskianCore_num_dvd_eight_of_norm_odd
      (a := a) (b := b) hodd
  have hodd_neg : (a ^ 2 + (-b) ^ 2) % 2 = 1 := by
    simpa using hodd
  have hMdiv : 8 ∣ M := by
    simpa [M] using wronskianCore_num_dvd_eight_of_norm_odd
      (a := a) (b := -b) hodd_neg
  unfold wronskianCore
  apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
  rw [mul_add]
  rw [show 8 * (N / 8) = N by
    simpa [mul_comm] using Int.ediv_mul_cancel hNdiv]
  rw [show 8 * (M / 8) = M by
    simpa [mul_comm] using Int.ediv_mul_cancel hMdiv]
  simp [N, M]
  ring

theorem wronskianCore_pi5_conj_pair_of_norm_odd {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    wronskianCore (a - 2 * b) (2 * a + b) +
        wronskianCore (a + 2 * b) (2 * a - b) =
      12 * (a ^ 2 - b ^ 2) := by
  let N : ℤ :=
    (-(a - 2 * b) - 3 * (2 * a + b)) ^ 2 -
      (3 * (a - 2 * b) - (2 * a + b)) ^ 2
  let M : ℤ :=
    (-(a + 2 * b) - 3 * (2 * a - b)) ^ 2 -
      (3 * (a + 2 * b) - (2 * a - b)) ^ 2
  have hodd_pi : ((a - 2 * b) ^ 2 + (2 * a + b) ^ 2) % 2 = 1 := by
    rw [show (a - 2 * b) ^ 2 + (2 * a + b) ^ 2 =
      5 * (a ^ 2 + b ^ 2) by ring]
    omega
  have hodd_pic : ((a + 2 * b) ^ 2 + (2 * a - b) ^ 2) % 2 = 1 := by
    rw [show (a + 2 * b) ^ 2 + (2 * a - b) ^ 2 =
      5 * (a ^ 2 + b ^ 2) by ring]
    omega
  have hNdiv : 8 ∣ N := by
    simpa [N] using wronskianCore_num_dvd_eight_of_norm_odd
      (a := a - 2 * b) (b := 2 * a + b) hodd_pi
  have hMdiv : 8 ∣ M := by
    simpa [M] using wronskianCore_num_dvd_eight_of_norm_odd
      (a := a + 2 * b) (b := 2 * a - b) hodd_pic
  unfold wronskianCore
  apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num)
  rw [mul_add]
  rw [show 8 * (N / 8) = N by
    simpa [mul_comm] using Int.ediv_mul_cancel hNdiv]
  rw [show 8 * (M / 8) = M by
    simpa [mul_comm] using Int.ediv_mul_cancel hMdiv]
  simp [N, M]
  ring

theorem gaussK_conj_pair_t0_identity (a b : ℤ)
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    gaussK (a,b) + gaussK (a,-b) =
      (gaussEps a - gaussEps b) * (a ^ 2 - b ^ 2) := by
  have hopp : gaussEps b = -gaussEps a := gaussEps_opposite_of_norm_odd hodd
  have hodd_neg : (a ^ 2 + (-b) ^ 2) % 2 = 1 := by
    simpa using hodd
  have h5_neg : (a ^ 2 + (-b) ^ 2) % 5 ≠ 0 := by
    simpa using h5
  rw [gaussK_t0_core a b hodd h5,
    gaussK_t0_core a (-b) hodd_neg h5_neg]
  rw [show -gaussEps a * wronskianCore a b +
      -gaussEps a * wronskianCore a (-b) =
      -gaussEps a * (wronskianCore a b + wronskianCore a (-b)) by ring]
  rw [wronskianCore_add_conj_of_norm_odd hodd, hopp]
  ring

@[simp] theorem gaussK_rotate90 (a b : ℤ) :
    gaussK (-b,a) = gaussK (a,b) := by
  simp [gaussK_explicit]
  ring_nf

@[simp] theorem gaussK_rotate180 (a b : ℤ) :
    gaussK (-a,-b) = gaussK (a,b) := by
  simp [gaussK_explicit]
  ring_nf

@[simp] theorem gaussK_rotate270 (a b : ℤ) :
    gaussK (b,-a) = gaussK (a,b) := by
  simp [gaussK_explicit]
  ring_nf





theorem gaussK_of_five_dvd_coords (a b : ℤ) :
    gaussK (5 * a, 5 * b) = 0 := by
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_not_selector]
  · rw [wronskianRSWeight_rot1_of_not_selector]
    · rw [wronskianRSWeight_rot2_of_not_selector]
      · rw [wronskianRSWeight_rot3_of_not_selector]
        · ring
        · omega
      · omega
    · omega
  · omega



@[simp] theorem gaussMul_five_left (z : GaussianInt) :
    gaussMul (5,0) z = (5 * z.1, 5 * z.2) := by
  cases z
  simp [gaussMul]

@[simp] theorem gaussMul_pi5_left (a b : ℤ) :
    gaussMul pi5 (a,b) = (a - 2 * b, 2 * a + b) := by
  unfold gaussMul pi5
  ext
  · ring
  · ring

@[simp] theorem gaussMul_piBar5_left (a b : ℤ) :
    gaussMul piBar5 (a,b) = (a + 2 * b, -2 * a + b) := by
  unfold gaussMul piBar5
  ext
  · ring
  · ring

theorem gaussK_piBar5_mul (a b : ℤ) :
    gaussK (gaussMul piBar5 (a,b)) = 0 := by
  rw [gaussMul_piBar5_left]
  rw [gaussK_explicit]
  rw [wronskianRSWeight_rot0_of_not_selector]
  · rw [wronskianRSWeight_rot1_of_not_selector]
    · rw [wronskianRSWeight_rot2_of_not_selector]
      · rw [wronskianRSWeight_rot3_of_not_selector]
        · ring
        · omega
      · omega
    · omega
  · omega

@[simp] theorem gaussEps_add_two_mul (a b : ℤ) :
    gaussEps (a + 2 * b) = gaussEps a := by
  unfold gaussEps
  by_cases h : a % 2 = 0
  · have h' : (a + 2 * b) % 2 = 0 := by omega
    simp [h, h']
  · have h' : (a + 2 * b) % 2 ≠ 0 := by omega
    simp [h]

@[simp] theorem gaussEps_sub_two_mul (a b : ℤ) :
    gaussEps (a - 2 * b) = gaussEps a := by
  unfold gaussEps
  by_cases h : a % 2 = 0
  · have h' : (a - 2 * b) % 2 = 0 := by omega
    simp [h, h']
  · have h' : (a - 2 * b) % 2 ≠ 0 := by omega
    simp [h]

theorem gaussEps_eq_of_mod_two {a b : ℤ} (h : a % 2 = b % 2) :
    gaussEps a = gaussEps b := by
  unfold gaussEps
  rw [h]

@[simp] theorem gaussEps_neg_add_mul_two (a b : ℤ) :
    gaussEps (-a + b * 2) = gaussEps a := by
  apply gaussEps_eq_of_mod_two
  omega

@[simp] theorem gaussEps_neg_sub_mul_two (a b : ℤ) :
    gaussEps (-a - b * 2) = gaussEps a := by
  apply gaussEps_eq_of_mod_two
  omega

@[simp] theorem gaussEps_mul_two_sub (a b : ℤ) :
    gaussEps (a * 2 - b) = gaussEps b := by
  apply gaussEps_eq_of_mod_two
  omega

@[simp] theorem gaussEps_neg_mul_two_add (a b : ℤ) :
    gaussEps (-(a * 2) + b) = gaussEps b := by
  apply gaussEps_eq_of_mod_two
  omega

@[simp] theorem gaussEps_neg_mul_two_sub (a b : ℤ) :
    gaussEps (-(a * 2) - b) = gaussEps b := by
  apply gaussEps_eq_of_mod_two
  omega

theorem gaussH_pi5_add_piBar5 (a b : ℤ) :
    gaussH (gaussMul pi5 (a,b)) + gaussH (gaussMul piBar5 (a,b)) =
      -6 * gaussH (a,b) := by
  rw [gaussMul_pi5_left, gaussMul_piBar5_left]
  unfold gaussH
  simp
  ring





theorem gaussEps_five_mul (a : ℤ) :
    gaussEps (5 * a) = gaussEps a := by
  apply gaussEps_eq_of_mod_two
  omega

theorem gaussH_five_mul (z : GaussianInt) :
    gaussH (gaussMul (5,0) z) = 25 * gaussH z := by
  rcases z with ⟨a, b⟩
  simp [gaussMul, gaussH, gaussEps_five_mul]
  ring



















def gaussA (z : GaussianInt) : ℤ :=
  z.1 ^ 2 - z.2 ^ 2

def gaussB (z : GaussianInt) : ℤ :=
  z.1 * z.2















theorem gaussK_pi5_mul_eq_neg_eps_mul_core (a b : ℤ)
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    gaussK (gaussMul pi5 (a,b)) =
      -gaussEps a * wronskianCore (a - 2 * b) (2 * a + b) := by
  have hodd_pi : ((a - 2 * b) ^ 2 + (2 * a + b) ^ 2) % 2 = 1 := by
    rw [show (a - 2 * b) ^ 2 + (2 * a + b) ^ 2 =
      5 * (a ^ 2 + b ^ 2) by ring]
    omega
  have hsel := pi5Selector_exists_int a b h5
  have hcore := gaussK_eq_neg_eps_mul_core_of_selector
    (a := a - 2 * b) (b := 2 * a + b) hodd_pi hsel
  simpa using hcore

theorem gaussK_pi5_conj_pair_recurrence (a b : ℤ)
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    gaussK (gaussMul pi5 (a,b)) + gaussK (gaussMul pi5 (a,-b)) =
      -6 * (gaussK (a,b) + gaussK (a,-b)) := by
  have hodd_neg : (a ^ 2 + (-b) ^ 2) % 2 = 1 := by
    simpa using hodd
  have h5_neg : (a ^ 2 + (-b) ^ 2) % 5 ≠ 0 := by
    simpa using h5
  have hopp : gaussEps b = -gaussEps a := gaussEps_opposite_of_norm_odd hodd
  rw [gaussK_pi5_mul_eq_neg_eps_mul_core a b hodd h5,
    gaussK_pi5_mul_eq_neg_eps_mul_core a (-b) hodd_neg h5_neg,
    gaussK_conj_pair_t0_identity a b hodd h5]
  rw [show a - 2 * -b = a + 2 * b by ring]
  rw [show 2 * a + -b = 2 * a - b by ring]
  rw [show -gaussEps a * wronskianCore (a - 2 * b) (2 * a + b) +
      -gaussEps a * wronskianCore (a + 2 * b) (2 * a - b) =
      -gaussEps a * (wronskianCore (a - 2 * b) (2 * a + b) +
        wronskianCore (a + 2 * b) (2 * a - b)) by ring]
  rw [wronskianCore_pi5_conj_pair_of_norm_odd hodd, hopp]
  ring











def piEndpointPart (z : GaussianInt) : ℤ :=
  2 * gaussA z - 3 * gaussB z





theorem piEndpointPart_pi5_pi5 (z : GaussianInt) :
    piEndpointPart (gaussMul pi5 (gaussMul pi5 z)) =
      -6 * piEndpointPart (gaussMul pi5 z) - 25 * piEndpointPart z := by
  rcases z with ⟨a, b⟩
  simp [piEndpointPart, gaussA, gaussB, gaussMul, pi5]
  ring



















/-! ## Explicit coefficient reindexing maps -/

theorem paritySign_eq_negOnePowInt (n : ℤ) :
    paritySign n = negOnePowInt ℤ n := by
  cases n with
  | ofNat a =>
      simp [paritySign, negOnePowInt]
      rw [neg_one_pow_eq_ite]
      by_cases h : Even a
      · have hn : (a : ℤ) % 2 = 0 := by
          have := Nat.even_iff.mp h
          exact_mod_cast this
        simp [h, hn]
      · have hn : (a : ℤ) % 2 ≠ 0 := by
          intro hc
          have hcNat : a % 2 = 0 := by exact_mod_cast hc
          exact h (Nat.even_iff.mpr hcNat)
        have hmod : (a : ℤ) % 2 = 1 := by omega
        simp [h, hmod]
  | negSucc a =>
      simp [paritySign, negOnePowInt]
      rw [neg_one_pow_eq_ite]
      by_cases h : Even (a + 1)
      · have hn : ((a : ℤ) + 1) % 2 = 0 := by
          have hnNat : (a + 1) % 2 = 0 := Nat.even_iff.mp h
          exact_mod_cast hnNat
        simp [h, hn]
      · have hn : ((a : ℤ) + 1) % 2 ≠ 0 := by
          intro hc
          have hcNat : (a + 1) % 2 = 0 := by exact_mod_cast hc
          exact h (Nat.even_iff.mpr hcNat)
        have hmod : ((a : ℤ) + 1) % 2 = 1 := by omega
        simp [h, hmod]

theorem negOnePowInt_add (k l : ℤ) :
    negOnePowInt ℤ (k + l) = negOnePowInt ℤ k * negOnePowInt ℤ l := by
  rw [show negOnePowInt ℤ (k + l) = ((k + l).negOnePow : ℤˣ) by
    cases k + l <;> simp [negOnePowInt, Int.negOnePow]]
  rw [Int.negOnePow_add]
  rw [show negOnePowInt ℤ k = (k.negOnePow : ℤˣ) by
    cases k <;> simp [negOnePowInt, Int.negOnePow]]
  rw [show negOnePowInt ℤ l = (l.negOnePow : ℤˣ) by
    cases l <;> simp [negOnePowInt, Int.negOnePow]]
  norm_num

theorem negOnePowInt_natCast (r : ℕ) :
    negOnePowInt ℤ (r : ℤ) = (-1 : ℤ) ^ r := by
  simp [negOnePowInt]

def triangularIndex (r : ℕ) : ℕ :=
  r * (r + 1) / 2

def jacobiToGauss (r s : ℕ) : GaussianInt :=
  ((r : ℤ) + (s : ℤ) + 1, (r : ℤ) - (s : ℤ))

theorem jacobiToGauss_R_eq (r s : ℕ) :
    (jacobiToGauss r s).1 - (jacobiToGauss r s).2 = 2 * (s : ℤ) + 1 := by
  unfold jacobiToGauss
  ring

theorem jacobiToGauss_S_eq (r s : ℕ) :
    (jacobiToGauss r s).1 + (jacobiToGauss r s).2 = 2 * (r : ℤ) + 1 := by
  unfold jacobiToGauss
  ring



theorem triangularIndex_injective : Function.Injective triangularIndex := by
  intro a b h
  exact triangular_strictMono.injective (by simpa [triangularIndex] using h)

theorem jacobiTripleSign_eq_sum_range_of_le {n N : ℕ} (hn : n ≤ N) :
    jacobiTripleSign n =
      ∑ r ∈ Finset.range (N + 1),
        if triangularIndex r = n then (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) else 0 := by
  by_cases htri : ∃ r ≤ n, n = triangularIndex r
  · obtain ⟨r, hrle, hr⟩ := htri
    rw [hr]
    have hrmem : r ∈ Finset.range (N + 1) := by
      simp
      omega
    rw [show jacobiTripleSign (triangularIndex r) =
        (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) by
      simpa [triangularIndex] using jacobiTripleSign_triangular r]
    symm
    trans (if triangularIndex r = triangularIndex r then
        (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) else 0)
    · apply Finset.sum_eq_single r
      · intro b _hb hbr
        by_cases hbtri : triangularIndex b = triangularIndex r
        · have hbr_eq : b = r := triangularIndex_injective hbtri
          exact False.elim (hbr hbr_eq)
        · simp [hbtri]
      · intro hrnot
        exact False.elim (hrnot hrmem)
    · simp
  · push_neg at htri
    rw [jacobiTripleSign_of_not_triangular]
    · symm
      apply Finset.sum_eq_zero
      intro r _hrmem
      by_cases hrn : triangularIndex r = n
      · have hrle : r ≤ n := by
          rw [← hrn]
          simpa [triangularIndex] using k_le_triangular r
        exact False.elim (htri r hrle hrn.symm)
      · simp [hrn]
    · intro k hk hkn
      exact htri k hk (by simpa [triangularIndex] using hkn)

theorem jacobiTripleSign_rat_eq_sum_range_of_le {n N : ℕ} (hn : n ≤ N) :
    ((jacobiTripleSign n : ℤ) : ℚ) =
      ∑ r ∈ Finset.range (N + 1),
        if triangularIndex r = n then
          (((-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) : ℤ) : ℚ)
        else 0 := by
  rw [jacobiTripleSign_eq_sum_range_of_le (n := n) (N := N) hn]
  norm_cast

theorem gaussEps_jacobiToGauss (r s : ℕ) :
    gaussEps (jacobiToGauss r s).1 = (-1 : ℤ) ^ r * (-1 : ℤ) ^ s := by
  have heps :
      gaussEps ((r : ℤ) + (s : ℤ) + 1) =
        paritySign ((r : ℤ) + (s : ℤ)) := by
    unfold gaussEps paritySign
    by_cases h : ((r : ℤ) + (s : ℤ)) % 2 = 0
    · have hA : ((r : ℤ) + (s : ℤ) + 1) % 2 ≠ 0 := by omega
      simp [h, hA]
    · have hA : ((r : ℤ) + (s : ℤ) + 1) % 2 = 0 := by omega
      simp [h, hA]
  rw [jacobiToGauss, heps, paritySign_eq_negOnePowInt,
    negOnePowInt_add, negOnePowInt_natCast, negOnePowInt_natCast]

theorem jacobiToGauss_H (r s : ℕ) :
    gaussH (jacobiToGauss r s) =
      jacobiTripleSign (triangularIndex r) * jacobiTripleSign (triangularIndex s) := by
  unfold triangularIndex
  rw [jacobiTripleSign_triangular, jacobiTripleSign_triangular]
  rw [show gaussH (jacobiToGauss r s) =
      gaussEps (jacobiToGauss r s).1 *
        ((jacobiToGauss r s).1 ^ 2 - (jacobiToGauss r s).2 ^ 2) by rfl]
  rw [gaussEps_jacobiToGauss]
  unfold jacobiToGauss
  ring_nf

theorem two_mul_int_triangularIndex (r : ℕ) :
    2 * (triangularIndex r : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
  unfold triangularIndex
  exact_mod_cast two_mul_triangular r

theorem jacobiToGauss_norm (r s : ℕ) :
    gaussNormSq (jacobiToGauss r s) =
      4 * ((triangularIndex r : ℤ) + (triangularIndex s : ℤ)) + 1 := by
  have hT_r := two_mul_int_triangularIndex r
  have hT_s := two_mul_int_triangularIndex s
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
  calc
    2 * gaussNormSq (jacobiToGauss r s)
        = 4 * ((r : ℤ) * ((r : ℤ) + 1) + (s : ℤ) * ((s : ℤ) + 1)) + 2 := by
          unfold gaussNormSq jacobiToGauss
          ring
    _ = 2 * (4 * ((triangularIndex r : ℤ) + (triangularIndex s : ℤ)) + 1) := by
          rw [← hT_r, ← hT_s]
          ring

def pentagonalToGauss (k l : ℤ) : GaussianInt :=
  (-k + 3 * l, -3 * k - l + 1)









theorem pentagonalToGauss_selector (k l : ℤ) :
    (-(pentagonalToGauss k l).1 - 3 * (pentagonalToGauss k l).2) = 10 * k - 3 ∧
      (3 * (pentagonalToGauss k l).1 - (pentagonalToGauss k l).2) = 10 * l - 1 := by
  unfold pentagonalToGauss
  constructor <;> ring





theorem pentagonalToGauss_rot0_selector (m n : ℤ) :
    (-(pentagonalToGauss m n).1 - 3 * (pentagonalToGauss m n).2) % 5 = 2 := by
  have h := (pentagonalToGauss_selector m n).1
  rw [h]
  omega

theorem pentagonalToGauss_wronskianRSWeight (k l : ℤ) :
    wronskianRSWeight
        ((pentagonalToGauss k l).1 - (pentagonalToGauss k l).2)
        ((pentagonalToGauss k l).1 + (pentagonalToGauss k l).2) =
      paritySign (k + l) * (((10 * k - 3) ^ 2 - (10 * l - 1) ^ 2) / 8) := by
  rw [wronskianRSWeight_rot0_of_selector]
  · unfold pentagonalToGauss
    have hq :
        (2 * (-k + 3 * l) - 4 * (-3 * k - l + 1) + 4) / 10 = k + l := by
      rw [show 2 * (-k + 3 * l) - 4 * (-3 * k - l + 1) + 4 =
          10 * (k + l) by ring]
      exact Int.mul_ediv_cancel_left (k + l) (by norm_num : (10 : ℤ) ≠ 0)
    rw [hq]
    congr 1
    ring_nf
  · unfold pentagonalToGauss
    omega

theorem two_dvd_pentagonal014_num (k : ℤ) :
    (2 : ℤ) ∣ k * (5 * k - 3) := by
  by_cases hk : k % 2 = 0
  · exact dvd_mul_of_dvd_left ((Int.dvd_iff_emod_eq_zero).mpr hk) (5 * k - 3)
  · have hfac : (5 * k - 3) % 2 = 0 := by omega
    exact dvd_mul_of_dvd_right ((Int.dvd_iff_emod_eq_zero).mpr hfac) k

theorem two_dvd_pentagonal023_num (k : ℤ) :
    (2 : ℤ) ∣ k * (5 * k - 1) := by
  by_cases hk : k % 2 = 0
  · exact dvd_mul_of_dvd_left ((Int.dvd_iff_emod_eq_zero).mpr hk) (5 * k - 1)
  · have hfac : (5 * k - 1) % 2 = 0 := by omega
    exact dvd_mul_of_dvd_right ((Int.dvd_iff_emod_eq_zero).mpr hfac) k

theorem two_mul_int_pentagonal014Exp (k : ℤ) :
    2 * (pentagonal014Exp k : ℤ) = k * (5 * k - 3) := by
  rw [int_coe_pentagonal014Exp]
  simpa [mul_comm] using Int.ediv_mul_cancel (two_dvd_pentagonal014_num k)

theorem two_mul_int_pentagonal023Exp (k : ℤ) :
    2 * (pentagonal023Exp k : ℤ) = k * (5 * k - 1) := by
  rw [int_coe_pentagonal023Exp]
  simpa [mul_comm] using Int.ediv_mul_cancel (two_dvd_pentagonal023_num k)

theorem pentagonalToGauss_norm (k l : ℤ) :
    gaussNormSq (pentagonalToGauss k l) =
      4 * ((pentagonal014Exp k : ℤ) + (pentagonal023Exp l : ℤ)) + 1 := by
  have h14 := two_mul_int_pentagonal014Exp k
  have h23 := two_mul_int_pentagonal023Exp l
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
  calc
    2 * gaussNormSq (pentagonalToGauss k l)
        = 4 * (k * (5 * k - 3) + l * (5 * l - 1)) + 2 := by
          unfold gaussNormSq pentagonalToGauss
          ring
    _ = 2 * (4 * ((pentagonal014Exp k : ℤ) + (pentagonal023Exp l : ℤ)) + 1) := by
          rw [← h14, ← h23]
          ring





theorem pentagonalWeight_ediv_eq (k l : ℤ) :
    (((10 * k - 3) ^ 2 - (10 * l - 1) ^ 2) / 8) =
      1 + 5 * ((pentagonal014Exp k : ℤ) - (pentagonal023Exp l : ℤ)) := by
  let q : ℤ := 1 + 5 * ((pentagonal014Exp k : ℤ) - (pentagonal023Exp l : ℤ))
  have h14 := two_mul_int_pentagonal014Exp k
  have h23 := two_mul_int_pentagonal023Exp l
  have hnum : (10 * k - 3) ^ 2 - (10 * l - 1) ^ 2 = 8 * q := by
    calc
      (10 * k - 3) ^ 2 - (10 * l - 1) ^ 2
          = 20 * (k * (5 * k - 3) - l * (5 * l - 1)) + 8 := by ring
      _ = 20 * (2 * (pentagonal014Exp k : ℤ) -
            2 * (pentagonal023Exp l : ℤ)) + 8 := by rw [← h14, ← h23]
      _ = 8 * q := by
            simp [q]
            ring
  rw [hnum]
  exact Int.mul_ediv_cancel_left q (by norm_num : (8 : ℤ) ≠ 0)

theorem pentagonalToGauss_wronskianCoeffWeight (k l : ℤ) :
    wronskianRSWeight
        ((pentagonalToGauss k l).1 - (pentagonalToGauss k l).2)
        ((pentagonalToGauss k l).1 + (pentagonalToGauss k l).2) =
      negOnePowInt ℤ k * negOnePowInt ℤ l *
        (1 + 5 * ((pentagonal014Exp k : ℤ) - (pentagonal023Exp l : ℤ))) := by
  rw [pentagonalToGauss_wronskianRSWeight, pentagonalWeight_ediv_eq,
    paritySign_eq_negOnePowInt, negOnePowInt_add]

theorem gaussK_pentagonalToGauss_eq_row0 (m n : ℤ) :
    gaussK (pentagonalToGauss m n) =
      wronskianRSWeight
        ((pentagonalToGauss m n).1 - (pentagonalToGauss m n).2)
        ((pentagonalToGauss m n).1 + (pentagonalToGauss m n).2) := by
  rw [gaussK_explicit]
  have h0 := pentagonalToGauss_rot0_selector m n
  rw [wronskianRSWeight_rot0_of_selector h0]
  rw [wronskianRSWeight_rot1_of_not_selector]
  · rw [wronskianRSWeight_rot2_of_not_selector]
    · rw [wronskianRSWeight_rot3_of_not_selector]
      · ring
      · unfold pentagonalToGauss
        omega
    · unfold pentagonalToGauss
      omega
  · unfold pentagonalToGauss
    omega

theorem pentagonalToGauss_norm_of_exp_sum {N : ℕ} {m n : ℤ}
    (h : pentagonal014Exp m + pentagonal023Exp n = N) :
    gaussNormSq (pentagonalToGauss m n) = 4 * (N : ℤ) + 1 := by
  rw [pentagonalToGauss_norm]
  exact_mod_cast congrArg (fun t : ℕ => 4 * t + 1) h

















theorem gaussK_pair_eq_gaussH_pair_sum_t0 {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1)
    (h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0) :
    gaussK (a,b) + gaussK (a,-b) = gaussH (a,b) + gaussH (a,-b) := by
  have hopp : gaussEps b = -gaussEps a := gaussEps_opposite_of_norm_odd hodd
  rw [gaussK_conj_pair_t0_identity a b hodd h5]
  simp [gaussH, hopp]
  ring

















theorem pentagonal014Coeff_eq_sum_Icc_of_le {n N : ℕ} (hn : n ≤ N) :
    pentagonal014Coeff ℚ n =
      ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        if pentagonal014Exp k = n then negOnePowInt ℚ k else 0 := by
  unfold pentagonal014Coeff
  have hsub : Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) ⊆
      Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    constructor <;> omega
  apply Finset.sum_subset hsub
  intro k _hkBig hkSmall
  by_cases h : pentagonal014Exp k = n
  · exact False.elim (hkSmall (pentagonal014Exp_mem_Icc_of_eq h))
  · simp [h]

theorem pentagonal023Coeff_eq_sum_Icc_of_le {n N : ℕ} (hn : n ≤ N) :
    pentagonal023Coeff ℚ n =
      ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        if pentagonal023Exp k = n then negOnePowInt ℚ k else 0 := by
  unfold pentagonal023Coeff
  have hsub : Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) ⊆
      Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    constructor <;> omega
  apply Finset.sum_subset hsub
  intro k _hkBig hkSmall
  by_cases h : pentagonal023Exp k = n
  · exact False.elim (hkSmall (pentagonal023Exp_mem_Icc_of_eq h))
  · simp [h]

theorem antidiagonal_indicator_pair (N i j : ℕ) (c : ℚ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        if j = ij.2 then if i = ij.1 then c else 0 else 0) =
      if i + j = N then c else 0 := by
  by_cases hsum : i + j = N
  · rw [if_pos hsum]
    trans (if j = (i, j).2 then if i = (i, j).1 then c else 0 else 0)
    · apply Finset.sum_eq_single (i, j)
      · intro x _hx hne
        by_cases hj : j = x.2
        · by_cases hi : i = x.1
          · exfalso
            apply hne
            ext <;> omega
          · simp [hj, hi]
        · simp [hj]
      · intro hnot
        exfalso
        apply hnot
        simp [Finset.HasAntidiagonal.mem_antidiagonal, hsum]
    · simp
  · rw [if_neg hsum]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hj : j = x.2
    · by_cases hi : i = x.1
      · exfalso
        have hxsum : x.1 + x.2 = N := by
          simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hx
        omega
      · simp [hj, hi]
    · simp [hj]

theorem antidiagonal_indicator_pair_rightWeight (N i j : ℕ) (c : ℚ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        (if j = ij.2 then if i = ij.1 then c else 0 else 0) * (ij.2 : ℚ)) =
      if i + j = N then c * (j : ℚ) else 0 := by
  by_cases hsum : i + j = N
  · rw [if_pos hsum]
    trans ((if j = (i, j).2 then if i = (i, j).1 then c else 0 else 0) *
        ((i, j).2 : ℚ))
    · apply Finset.sum_eq_single (i, j)
      · intro x _hx hne
        by_cases hj : j = x.2
        · by_cases hi : i = x.1
          · exfalso
            apply hne
            ext <;> omega
          · simp [hj, hi]
        · simp [hj]
      · intro hnot
        exfalso
        apply hnot
        simp [Finset.HasAntidiagonal.mem_antidiagonal, hsum]
    · simp
  · rw [if_neg hsum]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hj : j = x.2
    · by_cases hi : i = x.1
      · exfalso
        have hxsum : x.1 + x.2 = N := by
          simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hx
        omega
      · simp [hj, hi]
    · simp [hj]

theorem antidiagonal_indicator_product (N : ℕ) (A B : Finset ℤ)
    (e1 e2 : ℤ → ℕ) (f g : ℤ → ℚ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      (∑ a ∈ A, if e1 a = ij.1 then f a else 0) *
        (∑ b ∈ B, if e2 b = ij.2 then g b else 0)) =
      ∑ a ∈ A, ∑ b ∈ B,
        if e1 a + e2 b = N then f a * g b else 0 := by
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _hb
  have hprod : ∀ x : ℕ × ℕ,
      (if e1 a = x.1 then f a else 0) * (if e2 b = x.2 then g b else 0) =
        if e2 b = x.2 then if e1 a = x.1 then f a * g b else 0 else 0 := by
    intro x
    by_cases hi : e1 a = x.1 <;> by_cases hj : e2 b = x.2 <;> simp [hi, hj]
  simp_rw [hprod]
  exact antidiagonal_indicator_pair N (e1 a) (e2 b) (f a * g b)

theorem antidiagonal_indicator_product_rightWeight (N : ℕ) (A B : Finset ℤ)
    (e1 e2 : ℤ → ℕ) (f g : ℤ → ℚ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      (∑ a ∈ A, if e1 a = ij.1 then f a else 0) *
        (∑ b ∈ B, if e2 b = ij.2 then g b else 0) * (ij.2 : ℚ)) =
      ∑ a ∈ A, ∑ b ∈ B,
        if e1 a + e2 b = N then f a * g b * (e2 b : ℚ) else 0 := by
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _hb
  have hprod : ∀ x : ℕ × ℕ,
      (if e1 a = x.1 then f a else 0) * (if e2 b = x.2 then g b else 0) =
        if e2 b = x.2 then if e1 a = x.1 then f a * g b else 0 else 0 := by
    intro x
    by_cases hi : e1 a = x.1 <;> by_cases hj : e2 b = x.2 <;> simp [hi, hj]
  simp_rw [hprod]
  exact antidiagonal_indicator_pair_rightWeight N (e1 a) (e2 b) (f a * g b)

theorem antidiagonal_indicator_product_nat (N : ℕ) (A B : Finset ℕ)
    (e1 e2 : ℕ → ℕ) (f g : ℕ → ℚ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      (∑ a ∈ A, if e1 a = ij.1 then f a else 0) *
        (∑ b ∈ B, if e2 b = ij.2 then g b else 0)) =
      ∑ a ∈ A, ∑ b ∈ B,
        if e1 a + e2 b = N then f a * g b else 0 := by
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _hb
  have hprod : ∀ x : ℕ × ℕ,
      (if e1 a = x.1 then f a else 0) * (if e2 b = x.2 then g b else 0) =
        if e2 b = x.2 then if e1 a = x.1 then f a * g b else 0 else 0 := by
    intro x
    by_cases hi : e1 a = x.1 <;> by_cases hj : e2 b = x.2 <;> simp [hi, hj]
  simp_rw [hprod]
  exact antidiagonal_indicator_pair N (e1 a) (e2 b) (f a * g b)

/-! ## Coefficientwise Wronskian reduction to Jacobi cube -/

/-- Raw Cauchy-product coefficient of
`P14*P23 + 5*(P23*theta(P14) - P14*theta(P23))`. -/
noncomputable def pentagonalWronskianCoeff (N : ℕ) : ℚ :=
  (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
    pentagonal014Coeff ℚ ij.1 * pentagonal023Coeff ℚ ij.2) +
  5 *
    ((∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        pentagonal023Coeff ℚ ij.1 * pentagonal014Coeff ℚ ij.2 * (ij.2 : ℚ)) -
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        pentagonal014Coeff ℚ ij.1 * pentagonal023Coeff ℚ ij.2 * (ij.2 : ℚ)))

/-- Cauchy-product coefficient of `(jacobiThetaPS ℚ)^2`. -/
def jacobiThetaSquareCoeff (N : ℕ) : ℚ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
    ((jacobiTripleSign ij.1 : ℤ) : ℚ) * ((jacobiTripleSign ij.2 : ℤ) : ℚ)

def jacobiSignAt (r : ℕ) : ℚ :=
  (((-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) : ℤ) : ℚ)

theorem jacobiSignAt_eq_jacobiTripleSign (r : ℕ) :
    jacobiSignAt r = ((jacobiTripleSign (triangularIndex r) : ℤ) : ℚ) := by
  unfold jacobiSignAt triangularIndex
  rw [jacobiTripleSign_triangular]

theorem jacobiExpandedWeight_eq_gaussH (r s : ℕ) :
    jacobiSignAt r * jacobiSignAt s = ((gaussH (jacobiToGauss r s) : ℤ) : ℚ) := by
  rw [jacobiSignAt_eq_jacobiTripleSign, jacobiSignAt_eq_jacobiTripleSign]
  rw [jacobiToGauss_H]
  norm_cast

def jacobiThetaSquareCoeffExpanded (N : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (N + 1),
    ∑ s ∈ Finset.range (N + 1),
      if triangularIndex r + triangularIndex s = N then
        jacobiSignAt r * jacobiSignAt s
      else 0

theorem jacobiThetaSquareCoeff_eq_expanded (N : ℕ) :
    jacobiThetaSquareCoeff N = jacobiThetaSquareCoeffExpanded N := by
  let R : Finset ℕ := Finset.range (N + 1)
  have hrew : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      ((jacobiTripleSign ij.1 : ℤ) : ℚ) =
        ∑ r ∈ R, if triangularIndex r = ij.1 then jacobiSignAt r else 0 := by
    intro ij hij
    have hsum : ij.1 + ij.2 = N := by simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hij
    have hle : ij.1 ≤ N := by omega
    simpa [R, jacobiSignAt] using
      jacobiTripleSign_rat_eq_sum_range_of_le (n := ij.1) (N := N) hle
  have hrew2 : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      ((jacobiTripleSign ij.2 : ℤ) : ℚ) =
        ∑ s ∈ R, if triangularIndex s = ij.2 then jacobiSignAt s else 0 := by
    intro ij hij
    have hsum : ij.1 + ij.2 = N := by simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hij
    have hle : ij.2 ≤ N := by omega
    simpa [R, jacobiSignAt] using
      jacobiTripleSign_rat_eq_sum_range_of_le (n := ij.2) (N := N) hle
  unfold jacobiThetaSquareCoeff jacobiThetaSquareCoeffExpanded
  calc
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      ((jacobiTripleSign ij.1 : ℤ) : ℚ) * ((jacobiTripleSign ij.2 : ℤ) : ℚ))
        = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
            (∑ r ∈ R, if triangularIndex r = ij.1 then jacobiSignAt r else 0) *
              (∑ s ∈ R, if triangularIndex s = ij.2 then jacobiSignAt s else 0) := by
            apply Finset.sum_congr rfl
            intro ij hij
            rw [hrew ij hij, hrew2 ij hij]
    _ = ∑ r ∈ R, ∑ s ∈ R,
          if triangularIndex r + triangularIndex s = N then
            jacobiSignAt r * jacobiSignAt s
          else 0 := by
          exact antidiagonal_indicator_product_nat N R R triangularIndex triangularIndex
            jacobiSignAt jacobiSignAt
    _ = ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
          if triangularIndex r + triangularIndex s = N then
            jacobiSignAt r * jacobiSignAt s
          else 0 := by
          simp [R]

def pentagonalCoeffPairWeight (k l : ℤ) : ℚ :=
  negOnePowInt ℚ k * negOnePowInt ℚ l *
    (1 + 5 * ((pentagonal014Exp k : ℚ) - (pentagonal023Exp l : ℚ)))

theorem intCast_negOnePowInt_rat (k : ℤ) :
    ((negOnePowInt ℤ k : ℤ) : ℚ) = negOnePowInt ℚ k := by
  simp [negOnePowInt]

theorem pentagonalCoeffPairWeight_eq_wronskianRSWeight (k l : ℤ) :
    pentagonalCoeffPairWeight k l =
      ((wronskianRSWeight
        ((pentagonalToGauss k l).1 - (pentagonalToGauss k l).2)
        ((pentagonalToGauss k l).1 + (pentagonalToGauss k l).2) : ℤ) : ℚ) := by
  rw [pentagonalToGauss_wronskianCoeffWeight]
  unfold pentagonalCoeffPairWeight
  norm_cast
  simp [intCast_negOnePowInt_rat]

theorem pentagonalCoeffPairWeight_eq_gaussK (k l : ℤ) :
    pentagonalCoeffPairWeight k l =
      ((gaussK (pentagonalToGauss k l) : ℤ) : ℚ) := by
  rw [gaussK_pentagonalToGauss_eq_row0, pentagonalCoeffPairWeight_eq_wronskianRSWeight]

noncomputable def pentagonalWronskianCoeffExpanded (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
    ∑ l ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
      if pentagonal014Exp k + pentagonal023Exp l = N then
        pentagonalCoeffPairWeight k l
      else 0

noncomputable def pentagonalShellPairs (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).product
      (Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)) |>.filter
    (fun kl => pentagonal014Exp kl.1 + pentagonal023Exp kl.2 = N)

noncomputable def normShellBox (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1)

/-- Full norm-shell Jacobi weight, normalized by the four sign symmetries.
The expected final orbit proof shows both expanded coefficient sums equal this
intermediate quantity. -/
noncomputable def fullNormShellHQuarterSum (N : ℕ) : ℚ :=
  (∑ A ∈ normShellBox N,
    ∑ B ∈ normShellBox N,
      if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then ((gaussH (A,B) : ℤ) : ℚ) else 0) / 4

def jacobiShellPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1)).product (Finset.range (N + 1)) |>.filter
    (fun rs => triangularIndex rs.1 + triangularIndex rs.2 = N)

noncomputable def fullNormShell (N : ℕ) : Finset GaussianInt :=
  (normShellBox N).product (normShellBox N) |>.filter
    (fun z => z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1)

def pentagonalSectorPred (z : GaussianInt) : Prop :=
  (-z.1 - 3 * z.2) % 5 = 2 ∧ (3 * z.1 - z.2) % 5 = 4

instance : DecidablePred pentagonalSectorPred := by
  intro z
  unfold pentagonalSectorPred
  infer_instance

noncomputable def pentagonalSector (N : ℕ) : Finset GaussianInt :=
  (fullNormShell N).filter pentagonalSectorPred

noncomputable def fullNormShellKSum (N : ℕ) : ℚ :=
  ∑ z ∈ fullNormShell N, ((gaussK z : ℤ) : ℚ)

/-! ### Wide norm shells for 5-recurrence bookkeeping -/

noncomputable def normShellBoxByNorm (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(M : ℤ)) (M : ℤ)

noncomputable def normShellByNorm (M : ℕ) : Finset GaussianInt :=
  (normShellBoxByNorm M).product (normShellBoxByNorm M) |>.filter
    (fun z => z.1 ^ 2 + z.2 ^ 2 = (M : ℤ))

noncomputable def normShellHSumByNorm (M : ℕ) : ℚ :=
  ∑ z ∈ normShellByNorm M, ((gaussH z : ℤ) : ℚ)

noncomputable def normShellKSumByNorm (M : ℕ) : ℚ :=
  ∑ z ∈ normShellByNorm M, ((gaussK z : ℤ) : ℚ)

def piDividesExact (z : GaussianInt) : Prop :=
  (z.1 + 2 * z.2) % 5 = 0 ∧ (-2 * z.1 + z.2) % 5 = 0

def piBarDividesExact (z : GaussianInt) : Prop :=
  (z.1 - 2 * z.2) % 5 = 0 ∧ (2 * z.1 + z.2) % 5 = 0

instance : DecidablePred piDividesExact := by
  intro z
  unfold piDividesExact
  infer_instance

instance : DecidablePred piBarDividesExact := by
  intro z
  unfold piBarDividesExact
  infer_instance

def gaussPiDiv (z : GaussianInt) : GaussianInt :=
  ((z.1 + 2 * z.2) / 5, (-2 * z.1 + z.2) / 5)

def gaussPiBarDiv (z : GaussianInt) : GaussianInt :=
  ((z.1 - 2 * z.2) / 5, (2 * z.1 + z.2) / 5)

def gaussFiveDiv (z : GaussianInt) : GaussianInt :=
  (z.1 / 5, z.2 / 5)

@[simp] theorem piDividesExact_gaussMul_pi5 (z : GaussianInt) :
    piDividesExact (gaussMul pi5 z) := by
  rcases z with ⟨a, b⟩
  simp [piDividesExact, gaussMul, pi5]
  constructor <;> omega

@[simp] theorem piBarDividesExact_gaussMul_piBar5 (z : GaussianInt) :
    piBarDividesExact (gaussMul piBar5 z) := by
  rcases z with ⟨a, b⟩
  simp [piBarDividesExact, gaussMul, piBar5]
  constructor <;> omega

@[simp] theorem gaussPiDiv_gaussMul_pi5 (z : GaussianInt) :
    gaussPiDiv (gaussMul pi5 z) = z := by
  rcases z with ⟨a, b⟩
  ext
  · simp [gaussPiDiv, gaussMul, pi5]
    rw [show a - 2 * b + 2 * (b + 2 * a) = 5 * a by ring]
    exact Int.mul_ediv_cancel_left a (by norm_num : (5 : ℤ) ≠ 0)
  · simp [gaussPiDiv, gaussMul, pi5]
    rw [show -(2 * (a - 2 * b)) + (b + 2 * a) = 5 * b by ring]
    exact Int.mul_ediv_cancel_left b (by norm_num : (5 : ℤ) ≠ 0)

@[simp] theorem gaussPiBarDiv_gaussMul_piBar5 (z : GaussianInt) :
    gaussPiBarDiv (gaussMul piBar5 z) = z := by
  rcases z with ⟨a, b⟩
  ext
  · simp [gaussPiBarDiv, gaussMul, piBar5]
    rw [show a + 2 * b - 2 * (b + -(2 * a)) = 5 * a by ring]
    exact Int.mul_ediv_cancel_left a (by norm_num : (5 : ℤ) ≠ 0)
  · simp [gaussPiBarDiv, gaussMul, piBar5]
    rw [show 2 * (a + 2 * b) + (b + -(2 * a)) = 5 * b by ring]
    exact Int.mul_ediv_cancel_left b (by norm_num : (5 : ℤ) ≠ 0)

theorem gaussMul_pi5_gaussPiDiv_of_piDividesExact {z : GaussianInt}
    (hz : piDividesExact z) :
    gaussMul pi5 (gaussPiDiv z) = z := by
  rcases z with ⟨a, b⟩
  rcases hz with ⟨h1, h2⟩
  have h1dvd : (5 : ℤ) ∣ a + 2 * b := (Int.dvd_iff_emod_eq_zero).mpr h1
  have h2dvd : (5 : ℤ) ∣ -2 * a + b := (Int.dvd_iff_emod_eq_zero).mpr h2
  have h1mul : 5 * ((a + 2 * b) / 5) = a + 2 * b := by
    simpa [mul_comm] using Int.ediv_mul_cancel h1dvd
  have h2mul : 5 * ((-2 * a + b) / 5) = -2 * a + b := by
    simpa [mul_comm] using Int.ediv_mul_cancel h2dvd
  have h2mul' : 5 * (((-(2 * a) + b) / 5)) = -(2 * a) + b := by
    have harg : -(2 * a) + b = -2 * a + b := by ring
    rw [harg]
    exact h2mul
  ext
  · simp [gaussPiDiv, gaussMul, pi5]
    apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
    calc
      5 * ((a + 2 * b) / 5 - 2 * ((-(2 * a) + b) / 5))
          = 5 * ((a + 2 * b) / 5) -
              2 * (5 * ((-(2 * a) + b) / 5)) := by ring
      _ = (a + 2 * b) - 2 * (-(2 * a) + b) := by rw [h1mul, h2mul']
      _ = 5 * a := by ring
  · simp [gaussPiDiv, gaussMul, pi5]
    apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
    calc
      5 * ((-(2 * a) + b) / 5 + 2 * ((a + 2 * b) / 5))
          = 5 * ((-(2 * a) + b) / 5) +
              2 * (5 * ((a + 2 * b) / 5)) := by ring
      _ = (-(2 * a) + b) + 2 * (a + 2 * b) := by rw [h2mul', h1mul]
      _ = 5 * b := by ring

theorem gaussMul_piBar5_gaussPiBarDiv_of_piBarDividesExact {z : GaussianInt}
    (hz : piBarDividesExact z) :
    gaussMul piBar5 (gaussPiBarDiv z) = z := by
  rcases z with ⟨a, b⟩
  rcases hz with ⟨h1, h2⟩
  have h1dvd : (5 : ℤ) ∣ a - 2 * b := (Int.dvd_iff_emod_eq_zero).mpr h1
  have h2dvd : (5 : ℤ) ∣ 2 * a + b := (Int.dvd_iff_emod_eq_zero).mpr h2
  have h1mul : 5 * ((a - 2 * b) / 5) = a - 2 * b := by
    simpa [mul_comm] using Int.ediv_mul_cancel h1dvd
  have h2mul : 5 * ((2 * a + b) / 5) = 2 * a + b := by
    simpa [mul_comm] using Int.ediv_mul_cancel h2dvd
  ext
  · simp [gaussPiBarDiv, gaussMul, piBar5]
    apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
    nlinarith
  · simp [gaussPiBarDiv, gaussMul, piBar5]
    apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
    nlinarith

@[simp] theorem gaussFiveDiv_gaussMul_five (z : GaussianInt) :
    gaussFiveDiv (gaussMul (5,0) z) = z := by
  rcases z with ⟨a, b⟩
  ext <;> simp [gaussFiveDiv, gaussMul]

theorem gaussMul_five_gaussFiveDiv_of_five_dvd_coords {z : GaussianInt}
    (ha : z.1 % 5 = 0) (hb : z.2 % 5 = 0) :
    gaussMul (5,0) (gaussFiveDiv z) = z := by
  rcases z with ⟨a, b⟩
  have hadvd : (5 : ℤ) ∣ a := (Int.dvd_iff_emod_eq_zero).mpr ha
  have hbdvd : (5 : ℤ) ∣ b := (Int.dvd_iff_emod_eq_zero).mpr hb
  have hamul : 5 * (a / 5) = a := by
    simpa [mul_comm] using Int.ediv_mul_cancel hadvd
  have hbmul : 5 * (b / 5) = b := by
    simpa [mul_comm] using Int.ediv_mul_cancel hbdvd
  ext <;> simp [gaussFiveDiv, gaussMul, hamul, hbmul]

theorem pi_or_piBarDividesExact_zmod5 :
    ∀ x y : ZMod 5,
      x ^ 2 + y ^ 2 = 0 →
        (x + 2 * y = 0 ∧ -2 * x + y = 0) ∨
          (x - 2 * y = 0 ∧ 2 * x + y = 0) := by
  decide

theorem pi_or_piBarDividesExact_of_norm_mod_five_zero (z : GaussianInt)
    (h5 : gaussNormSq z % 5 = 0) :
    piDividesExact z ∨ piBarDividesExact z := by
  rcases z with ⟨a, b⟩
  have hz : (a : ZMod 5) ^ 2 + (b : ZMod 5) ^ 2 = 0 := by
    have hcast : (((a ^ 2 + b ^ 2 : ℤ) : ZMod 5) = 0) := by
      have hdvd : (5 : ℤ) ∣ a ^ 2 + b ^ 2 := by
        exact (Int.dvd_iff_emod_eq_zero).mpr (by simpa [gaussNormSq] using h5)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 5).mpr hdvd
    simpa [Int.cast_pow] using hcast
  rcases pi_or_piBarDividesExact_zmod5 (a : ZMod 5) (b : ZMod 5) hz with hpi | hpibar
  · left
    constructor
    · have hm : (((a + 2 * b : ℤ) : ZMod 5) = (0 : ZMod 5)) := by
        simpa using hpi.1
      have hmod := (ZMod.intCast_eq_intCast_iff (a + 2 * b) 0 5).mp hm
      simpa using Int.ModEq.eq hmod
    · have hm : (((-2 * a + b : ℤ) : ZMod 5) = (0 : ZMod 5)) := by
        simpa using hpi.2
      have hmod := (ZMod.intCast_eq_intCast_iff (-2 * a + b) 0 5).mp hm
      simpa using Int.ModEq.eq hmod
  · right
    constructor
    · have hm : (((a - 2 * b : ℤ) : ZMod 5) = (0 : ZMod 5)) := by
        simpa using hpibar.1
      have hmod := (ZMod.intCast_eq_intCast_iff (a - 2 * b) 0 5).mp hm
      simpa using Int.ModEq.eq hmod
    · have hm : (((2 * a + b : ℤ) : ZMod 5) = (0 : ZMod 5)) := by
        simpa using hpibar.2
      have hmod := (ZMod.intCast_eq_intCast_iff (2 * a + b) 0 5).mp hm
      simpa using Int.ModEq.eq hmod

theorem five_dvd_coords_of_pi_and_piBarDividesExact {z : GaussianInt}
    (hpi : piDividesExact z) (hpibar : piBarDividesExact z) :
    z.1 % 5 = 0 ∧ z.2 % 5 = 0 := by
  rcases z with ⟨a, b⟩
  rcases hpi with ⟨hpi1, hpi2⟩
  rcases hpibar with ⟨hbar1, hbar2⟩
  constructor <;> omega

theorem pi_and_piBarDividesExact_of_five_dvd_coords {z : GaussianInt}
    (ha : z.1 % 5 = 0) (hb : z.2 % 5 = 0) :
    piDividesExact z ∧ piBarDividesExact z := by
  rcases z with ⟨a, b⟩
  constructor <;> constructor <;> omega

theorem mem_normShellBoxByNorm_of_norm_eq {M : ℕ} {A B : ℤ}
    (h : A ^ 2 + B ^ 2 = (M : ℤ)) :
    A ∈ normShellBoxByNorm M ∧ B ∈ normShellBoxByNorm M := by
  have hA_sq : A ^ 2 ≤ (M : ℤ) := by
    have hB : 0 ≤ B ^ 2 := sq_nonneg B
    nlinarith
  have hB_sq : B ^ 2 ≤ (M : ℤ) := by
    have hA : 0 ≤ A ^ 2 := sq_nonneg A
    nlinarith
  constructor
  · simp [normShellBoxByNorm]
    constructor
    · by_contra hlt
      push_neg at hlt
      nlinarith
    · by_contra hgt
      push_neg at hgt
      nlinarith
  · simp [normShellBoxByNorm]
    constructor
    · by_contra hlt
      push_neg at hlt
      nlinarith
    · by_contra hgt
      push_neg at hgt
      nlinarith

theorem normShellHSumByNorm_pi_reindex (M : ℕ) :
    (∑ z ∈ normShellByNorm M,
        ((gaussH (gaussMul pi5 z) : ℤ) : ℚ)) =
      ∑ w ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussH w : ℤ) : ℚ) := by
  refine Finset.sum_bij'
    (fun z _hz => gaussMul pi5 z)
    (fun w _hw => gaussPiDiv w)
    ?hi ?hj ?left ?right ?h
  · intro z hz
    rw [Finset.mem_filter]
    constructor
    · have hz' := hz
      rw [normShellByNorm, Finset.mem_filter] at hz'
      have hzNorm : gaussNormSq z = (M : ℤ) := by
        simpa [gaussNormSq] using hz'.2
      have hnorm : (gaussMul pi5 z).1 ^ 2 + (gaussMul pi5 z).2 ^ 2 =
          ((5 * M : ℕ) : ℤ) := by
        have hmul := gaussNormSq_mul pi5 z
        rw [gaussNormSq_pi5, hzNorm] at hmul
        simpa [gaussNormSq, Nat.cast_mul] using hmul
      have hbox := mem_normShellBoxByNorm_of_norm_eq (M := 5 * M) hnorm
      simp [normShellByNorm, hbox.1, hbox.2, hnorm]
    · exact piDividesExact_gaussMul_pi5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwShell, hwPi⟩
    have hwShell' := hwShell
    rw [normShellByNorm, Finset.mem_filter] at hwShell'
    have hwNorm : gaussNormSq w = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hwShell'.2
    have hright := gaussMul_pi5_gaussPiDiv_of_piDividesExact hwPi
    have hnormDiv : gaussNormSq (gaussPiDiv w) = (M : ℤ) := by
      have hnormEq := congrArg gaussNormSq hright
      rw [gaussNormSq_mul, gaussNormSq_pi5, hwNorm] at hnormEq
      apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
      simpa [Nat.cast_mul] using hnormEq
    have hbox := mem_normShellBoxByNorm_of_norm_eq
      (M := M) (by simpa [gaussNormSq] using hnormDiv)
    rw [normShellByNorm, Finset.mem_filter]
    constructor
    · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
    · simpa [gaussNormSq] using hnormDiv
  · intro z hz
    exact gaussPiDiv_gaussMul_pi5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact gaussMul_pi5_gaussPiDiv_of_piDividesExact hw.2
  · intro z hz
    rfl

theorem normShellHSumByNorm_piBar_reindex (M : ℕ) :
    (∑ z ∈ normShellByNorm M,
        ((gaussH (gaussMul piBar5 z) : ℤ) : ℚ)) =
      ∑ w ∈ (normShellByNorm (5 * M)).filter piBarDividesExact,
        ((gaussH w : ℤ) : ℚ) := by
  refine Finset.sum_bij'
    (fun z _hz => gaussMul piBar5 z)
    (fun w _hw => gaussPiBarDiv w)
    ?hi ?hj ?left ?right ?h
  · intro z hz
    rw [Finset.mem_filter]
    constructor
    · have hz' := hz
      rw [normShellByNorm, Finset.mem_filter] at hz'
      have hzNorm : gaussNormSq z = (M : ℤ) := by
        simpa [gaussNormSq] using hz'.2
      have hnorm : (gaussMul piBar5 z).1 ^ 2 + (gaussMul piBar5 z).2 ^ 2 =
          ((5 * M : ℕ) : ℤ) := by
        have hmul := gaussNormSq_mul piBar5 z
        rw [gaussNormSq_piBar5, hzNorm] at hmul
        simpa [gaussNormSq, Nat.cast_mul] using hmul
      have hbox := mem_normShellBoxByNorm_of_norm_eq (M := 5 * M) hnorm
      simp [normShellByNorm, hbox.1, hbox.2, hnorm]
    · exact piBarDividesExact_gaussMul_piBar5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwShell, hwPiBar⟩
    have hwShell' := hwShell
    rw [normShellByNorm, Finset.mem_filter] at hwShell'
    have hwNorm : gaussNormSq w = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hwShell'.2
    have hright := gaussMul_piBar5_gaussPiBarDiv_of_piBarDividesExact hwPiBar
    have hnormDiv : gaussNormSq (gaussPiBarDiv w) = (M : ℤ) := by
      have hnormEq := congrArg gaussNormSq hright
      rw [gaussNormSq_mul, gaussNormSq_piBar5, hwNorm] at hnormEq
      apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
      simpa [Nat.cast_mul] using hnormEq
    have hbox := mem_normShellBoxByNorm_of_norm_eq
      (M := M) (by simpa [gaussNormSq] using hnormDiv)
    rw [normShellByNorm, Finset.mem_filter]
    constructor
    · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
    · simpa [gaussNormSq] using hnormDiv
  · intro z hz
    exact gaussPiBarDiv_gaussMul_piBar5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact gaussMul_piBar5_gaussPiBarDiv_of_piBarDividesExact hw.2
  · intro z hz
    rfl

theorem normShellHSumByNorm_five_filter_decomp (M : ℕ) :
    normShellHSumByNorm (5 * M) =
      (∑ z ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussH z : ℤ) : ℚ)) +
      (∑ z ∈ (normShellByNorm (5 * M)).filter piBarDividesExact,
        ((gaussH z : ℤ) : ℚ)) -
      ∑ z ∈ (normShellByNorm (5 * M)).filter
          (fun z => piDividesExact z ∧ piBarDividesExact z),
        ((gaussH z : ℤ) : ℚ) := by
  let S := normShellByNorm (5 * M)
  let W : GaussianInt → ℚ := fun z => ((gaussH z : ℤ) : ℚ)
  have hcover : ∀ z ∈ S, piDividesExact z ∨ piBarDividesExact z := by
    intro z hz
    have hz' := hz
    dsimp [S] at hz'
    rw [normShellByNorm, Finset.mem_filter] at hz'
    have hnorm : gaussNormSq z = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hz'.2
    apply pi_or_piBarDividesExact_of_norm_mod_five_zero
    rw [hnorm]
    omega
  have hpoint : ∀ z ∈ S,
      W z =
        (if piDividesExact z then W z else 0) +
          (if piBarDividesExact z then W z else 0) -
          (if piDividesExact z ∧ piBarDividesExact z then W z else 0) := by
    intro z hz
    rcases hcover z hz with hpi | hpibar
    · by_cases hbar : piBarDividesExact z <;> simp [W, hpi, hbar]
    · by_cases hpi : piDividesExact z <;> simp [W, hpi, hpibar]
  calc
    normShellHSumByNorm (5 * M)
        = ∑ z ∈ S, W z := by
            simp [normShellHSumByNorm, S, W]
    _ = ∑ z ∈ S,
          ((if piDividesExact z then W z else 0) +
            (if piBarDividesExact z then W z else 0) -
            (if piDividesExact z ∧ piBarDividesExact z then W z else 0)) := by
            apply Finset.sum_congr rfl
            intro z hz
            exact hpoint z hz
    _ =
      (∑ z ∈ S, if piDividesExact z then W z else 0) +
      (∑ z ∈ S, if piBarDividesExact z then W z else 0) -
      ∑ z ∈ S, if piDividesExact z ∧ piBarDividesExact z then W z else 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ =
      (∑ z ∈ S.filter piDividesExact, W z) +
      (∑ z ∈ S.filter piBarDividesExact, W z) -
      ∑ z ∈ S.filter (fun z => piDividesExact z ∧ piBarDividesExact z), W z := by
        rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    _ =
      (∑ z ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussH z : ℤ) : ℚ)) +
      (∑ z ∈ (normShellByNorm (5 * M)).filter piBarDividesExact,
        ((gaussH z : ℤ) : ℚ)) -
      ∑ z ∈ (normShellByNorm (5 * M)).filter
          (fun z => piDividesExact z ∧ piBarDividesExact z),
        ((gaussH z : ℤ) : ℚ) := by
        simp [S, W]

theorem normShellHSumByNorm_pi_filters_add (M : ℕ) :
    (∑ z ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussH z : ℤ) : ℚ)) +
      (∑ z ∈ (normShellByNorm (5 * M)).filter piBarDividesExact,
        ((gaussH z : ℤ) : ℚ)) =
      -6 * normShellHSumByNorm M := by
  rw [← normShellHSumByNorm_pi_reindex M,
    ← normShellHSumByNorm_piBar_reindex M]
  calc
    (∑ z ∈ normShellByNorm M, ((gaussH (gaussMul pi5 z) : ℤ) : ℚ)) +
        (∑ z ∈ normShellByNorm M, ((gaussH (gaussMul piBar5 z) : ℤ) : ℚ))
        = ∑ z ∈ normShellByNorm M,
            (((gaussH (gaussMul pi5 z) : ℤ) : ℚ) +
              ((gaussH (gaussMul piBar5 z) : ℤ) : ℚ)) := by
            rw [Finset.sum_add_distrib]
    _ = ∑ z ∈ normShellByNorm M, -6 * ((gaussH z : ℤ) : ℚ) := by
            apply Finset.sum_congr rfl
            intro z _hz
            rcases z with ⟨a, b⟩
            exact_mod_cast gaussH_pi5_add_piBar5 a b
    _ = -6 * normShellHSumByNorm M := by
            rw [← Finset.mul_sum]
            simp [normShellHSumByNorm]

theorem normShellHSumByNorm_inter_filter_reindex_of_five_dvd
    (M : ℕ) (hM : M % 5 = 0) :
    (∑ z ∈ (normShellByNorm (5 * M)).filter
        (fun z => piDividesExact z ∧ piBarDividesExact z),
        ((gaussH z : ℤ) : ℚ)) =
      25 * normShellHSumByNorm (M / 5) := by
  have hdiv : 5 ∣ M := Nat.dvd_of_mod_eq_zero hM
  have hMmul : 5 * (M / 5) = M := Nat.mul_div_cancel' hdiv
  have hMcast : (M : ℤ) = 5 * ((M / 5 : ℕ) : ℤ) := by
    exact_mod_cast hMmul.symm
  have hbij :
      (∑ z ∈ normShellByNorm (M / 5),
          ((gaussH (gaussMul (5,0) z) : ℤ) : ℚ)) =
        ∑ w ∈ (normShellByNorm (5 * M)).filter
            (fun w => piDividesExact w ∧ piBarDividesExact w),
          ((gaussH w : ℤ) : ℚ) := by
    refine Finset.sum_bij'
      (fun z _hz => gaussMul (5,0) z)
      (fun w _hw => gaussFiveDiv w)
      ?hi ?hj ?left ?right ?h
    · intro z hz
      rw [Finset.mem_filter]
      constructor
      · have hz' := hz
        rw [normShellByNorm, Finset.mem_filter] at hz'
        have hzNorm : gaussNormSq z = ((M / 5 : ℕ) : ℤ) := by
          simpa [gaussNormSq] using hz'.2
        have hnorm : (gaussMul (5,0) z).1 ^ 2 + (gaussMul (5,0) z).2 ^ 2 =
            ((5 * M : ℕ) : ℤ) := by
          have hmul := gaussNormSq_mul (5,0) z
          have hfive : gaussNormSq (5,0) = 25 := by norm_num [gaussNormSq]
          rw [hfive, hzNorm] at hmul
          have htarget : gaussNormSq (gaussMul (5,0) z) = ((5 * M : ℕ) : ℤ) := by
            rw [hmul]
            norm_num [Nat.cast_mul]
            nlinarith
          simpa [gaussNormSq] using htarget
        have hbox := mem_normShellBoxByNorm_of_norm_eq (M := 5 * M) hnorm
        rw [normShellByNorm, Finset.mem_filter]
        constructor
        · simpa [gaussMul_five_left] using Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
        · simpa [gaussMul_five_left, Nat.cast_mul] using hnorm
      · have hcoords : (gaussMul (5,0) z).1 % 5 = 0 ∧
            (gaussMul (5,0) z).2 % 5 = 0 := by
          rcases z with ⟨a, b⟩
          simp [gaussMul]
        exact pi_and_piBarDividesExact_of_five_dvd_coords hcoords.1 hcoords.2
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw with ⟨hwShell, hboth⟩
      have hcoords := five_dvd_coords_of_pi_and_piBarDividesExact hboth.1 hboth.2
      have hright := gaussMul_five_gaussFiveDiv_of_five_dvd_coords hcoords.1 hcoords.2
      have hwShell' := hwShell
      rw [normShellByNorm, Finset.mem_filter] at hwShell'
      have hwNorm : gaussNormSq w = ((5 * M : ℕ) : ℤ) := by
        simpa [gaussNormSq] using hwShell'.2
      have hnormDiv : gaussNormSq (gaussFiveDiv w) = ((M / 5 : ℕ) : ℤ) := by
        have hnormEq := congrArg gaussNormSq hright
        rw [gaussNormSq_mul] at hnormEq
        have hfive : gaussNormSq (5,0) = 25 := by norm_num [gaussNormSq]
        rw [hfive, hwNorm] at hnormEq
        norm_num [Nat.cast_mul] at hnormEq
        nlinarith
      have hbox := mem_normShellBoxByNorm_of_norm_eq
        (M := M / 5) (by simpa [gaussNormSq] using hnormDiv)
      rw [normShellByNorm, Finset.mem_filter]
      constructor
      · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
      · simpa [gaussNormSq] using hnormDiv
    · intro z hz
      exact gaussFiveDiv_gaussMul_five z
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hcoords := five_dvd_coords_of_pi_and_piBarDividesExact hw.2.1 hw.2.2
      exact gaussMul_five_gaussFiveDiv_of_five_dvd_coords hcoords.1 hcoords.2
    · intro z hz
      rfl
  calc
    (∑ z ∈ (normShellByNorm (5 * M)).filter
        (fun z => piDividesExact z ∧ piBarDividesExact z),
        ((gaussH z : ℤ) : ℚ))
        = ∑ z ∈ normShellByNorm (M / 5),
            ((gaussH (gaussMul (5,0) z) : ℤ) : ℚ) := hbij.symm
    _ = ∑ z ∈ normShellByNorm (M / 5),
          25 * ((gaussH z : ℤ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro z _hz
          exact_mod_cast gaussH_five_mul z
    _ = 25 * normShellHSumByNorm (M / 5) := by
          rw [← Finset.mul_sum]
          simp [normShellHSumByNorm]

theorem normShellHSumByNorm_inter_filter_eq_zero_of_not_five_dvd
    (M : ℕ) (hM : M % 5 ≠ 0) :
    (∑ z ∈ (normShellByNorm (5 * M)).filter
        (fun z => piDividesExact z ∧ piBarDividesExact z),
        ((gaussH z : ℤ) : ℚ)) = 0 := by
  have hMZ : ((M : ℤ) % 5) ≠ 0 := by omega
  apply Finset.sum_eq_zero
  intro z hz
  rw [Finset.mem_filter] at hz
  rcases hz with ⟨hzShell, hboth⟩
  rcases z with ⟨a, b⟩
  have hcoords := five_dvd_coords_of_pi_and_piBarDividesExact hboth.1 hboth.2
  have hadvd : (5 : ℤ) ∣ a := (Int.dvd_iff_emod_eq_zero).mpr hcoords.1
  have hbdvd : (5 : ℤ) ∣ b := (Int.dvd_iff_emod_eq_zero).mpr hcoords.2
  rcases hadvd with ⟨a0, ha0⟩
  rcases hbdvd with ⟨b0, hb0⟩
  rw [normShellByNorm, Finset.mem_filter] at hzShell
  have hnorm : a ^ 2 + b ^ 2 = ((5 * M : ℕ) : ℤ) := by
    simpa [gaussNormSq] using hzShell.2
  rw [ha0, hb0] at hnorm
  norm_num [Nat.cast_mul] at hnorm
  have hMeq : (M : ℤ) = 5 * (a0 ^ 2 + b0 ^ 2) := by
    nlinarith
  have hMzero : ((M : ℤ) % 5) = 0 := by
    rw [hMeq]
    omega
  exact False.elim (hMZ hMzero)

theorem normShellHSumByNorm_five_mul_recurrence_of_five_dvd
    (M : ℕ) (hM : M % 5 = 0) :
    normShellHSumByNorm (5 * M) =
      -6 * normShellHSumByNorm M - 25 * normShellHSumByNorm (M / 5) := by
  rw [normShellHSumByNorm_five_filter_decomp,
    normShellHSumByNorm_pi_filters_add,
    normShellHSumByNorm_inter_filter_reindex_of_five_dvd M hM]

theorem normShellHSumByNorm_five_mul_recurrence_of_not_five_dvd
    (M : ℕ) (hM : M % 5 ≠ 0) :
    normShellHSumByNorm (5 * M) =
      -6 * normShellHSumByNorm M := by
  rw [normShellHSumByNorm_five_filter_decomp,
    normShellHSumByNorm_pi_filters_add,
    normShellHSumByNorm_inter_filter_eq_zero_of_not_five_dvd M hM]
  ring

theorem normShellKSumByNorm_pi_reindex (M : ℕ) :
    (∑ z ∈ normShellByNorm M,
        ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)) =
      ∑ w ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussK w : ℤ) : ℚ) := by
  refine Finset.sum_bij'
    (fun z _hz => gaussMul pi5 z)
    (fun w _hw => gaussPiDiv w)
    ?hi ?hj ?left ?right ?h
  · intro z hz
    rw [Finset.mem_filter]
    constructor
    · have hz' := hz
      rw [normShellByNorm, Finset.mem_filter] at hz'
      have hzNorm : gaussNormSq z = (M : ℤ) := by
        simpa [gaussNormSq] using hz'.2
      have hnorm : (gaussMul pi5 z).1 ^ 2 + (gaussMul pi5 z).2 ^ 2 =
          ((5 * M : ℕ) : ℤ) := by
        have hmul := gaussNormSq_mul pi5 z
        rw [gaussNormSq_pi5, hzNorm] at hmul
        simpa [gaussNormSq, Nat.cast_mul] using hmul
      have hbox := mem_normShellBoxByNorm_of_norm_eq (M := 5 * M) hnorm
      simp [normShellByNorm, hbox.1, hbox.2, hnorm]
    · exact piDividesExact_gaussMul_pi5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwShell, hwPi⟩
    have hwShell' := hwShell
    rw [normShellByNorm, Finset.mem_filter] at hwShell'
    have hwNorm : gaussNormSq w = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hwShell'.2
    have hright := gaussMul_pi5_gaussPiDiv_of_piDividesExact hwPi
    have hnormDiv : gaussNormSq (gaussPiDiv w) = (M : ℤ) := by
      have hnormEq := congrArg gaussNormSq hright
      rw [gaussNormSq_mul, gaussNormSq_pi5, hwNorm] at hnormEq
      apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
      simpa [Nat.cast_mul] using hnormEq
    have hbox := mem_normShellBoxByNorm_of_norm_eq
      (M := M) (by simpa [gaussNormSq] using hnormDiv)
    rw [normShellByNorm, Finset.mem_filter]
    constructor
    · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
    · simpa [gaussNormSq] using hnormDiv
  · intro z hz
    exact gaussPiDiv_gaussMul_pi5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact gaussMul_pi5_gaussPiDiv_of_piDividesExact hw.2
  · intro z hz
    rfl

theorem gaussK_eq_zero_of_piBarDividesExact {z : GaussianInt}
    (hz : piBarDividesExact z) :
    gaussK z = 0 := by
  have hmul := gaussMul_piBar5_gaussPiBarDiv_of_piBarDividesExact hz
  rw [← hmul]
  rcases gaussPiBarDiv z with ⟨a, b⟩
  exact gaussK_piBar5_mul a b

theorem gaussK_gaussMul_five_eq_zero (z : GaussianInt) :
    gaussK (gaussMul (5,0) z) = 0 := by
  rcases z with ⟨a, b⟩
  simpa [gaussMul_five_left] using gaussK_of_five_dvd_coords a b

theorem gaussK_gaussMul_pi5_eq_zero_of_piBarDividesExact {z : GaussianInt}
    (hz : piBarDividesExact z) :
    gaussK (gaussMul pi5 z) = 0 := by
  have hmul := gaussMul_piBar5_gaussPiBarDiv_of_piBarDividesExact hz
  rw [← hmul]
  rw [← gaussMul_assoc, gaussMul_pi5_piBar5]
  exact gaussK_gaussMul_five_eq_zero (gaussPiBarDiv z)

theorem gaussK_gaussMul_pi5_pi5_eq_zero_of_piBarDividesExact {z : GaussianInt}
    (hz : piBarDividesExact z) :
    gaussK (gaussMul pi5 (gaussMul pi5 z)) = 0 := by
  have hmul := gaussMul_piBar5_gaussPiBarDiv_of_piBarDividesExact hz
  rw [← hmul]
  rw [show gaussMul pi5 (gaussMul pi5 (gaussMul piBar5 (gaussPiBarDiv z))) =
      gaussMul (5,0) (gaussMul pi5 (gaussPiBarDiv z)) by
    rcases gaussPiBarDiv z with ⟨a, b⟩
    ext <;> simp [gaussMul, pi5, piBar5] <;> ring]
  exact gaussK_gaussMul_five_eq_zero (gaussMul pi5 (gaussPiBarDiv z))

theorem wronskianSelector_exists_of_piDividesExact_not_piBar
    (a b : ℤ) (hpi : piDividesExact (a,b))
    (hbar : ¬ piBarDividesExact (a,b)) :
    (-a - 3 * b) % 5 = 2 ∨ (-3 * a + b) % 5 = 2 ∨
      (a + 3 * b) % 5 = 2 ∨ (3 * a - b) % 5 = 2 := by
  unfold piDividesExact at hpi
  change ¬ ((a - 2 * b) % 5 = 0 ∧ (2 * a + b) % 5 = 0) at hbar
  have hb0 : b % 5 ≠ 0 := by
    intro hb
    apply hbar
    constructor <;> omega
  have hb_nonneg : 0 ≤ b % 5 :=
    Int.emod_nonneg b (by norm_num : (5 : ℤ) ≠ 0)
  have hb_lt : b % 5 < 5 :=
    Int.emod_lt_of_pos b (by norm_num : (0 : ℤ) < 5)
  have hbcases : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by
    omega
  rcases hbcases with hb1 | hb2 | hb3 | hb4
  · right
    left
    omega
  · right
    right
    left
    omega
  · left
    omega
  · right
    right
    right
    omega

theorem wronskianSelector_exists_of_not_piBarDividesExact
    (a b : ℤ) (hbar : ¬ piBarDividesExact (a,b)) :
    (-a - 3 * b) % 5 = 2 ∨ (-3 * a + b) % 5 = 2 ∨
      (a + 3 * b) % 5 = 2 ∨ (3 * a - b) % 5 = 2 := by
  by_cases h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0
  · exact wronskianSelector_exists_int a b h5
  · have h5zero : gaussNormSq (a,b) % 5 = 0 := by
      simp [gaussNormSq]
      omega
    rcases pi_or_piBarDividesExact_of_norm_mod_five_zero (a,b) h5zero with hpi | hpibar
    · exact wronskianSelector_exists_of_piDividesExact_not_piBar a b hpi hbar
    · exact False.elim (hbar hpibar)

theorem two_mul_neg_wronskianCore_eq_piEndpointPart (a b : ℤ)
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    2 * (-wronskianCore a b) = piEndpointPart (a,b) := by
  let N : ℤ := (-a - 3 * b) ^ 2 - (3 * a - b) ^ 2
  have hNdiv : 8 ∣ N := by
    simpa [N] using
      wronskianCore_num_dvd_eight_of_norm_odd (a := a) (b := b) hodd
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
  change 4 * (2 * (-(N / 8))) = 4 * piEndpointPart (a,b)
  rw [show 4 * (2 * (-(N / 8))) = -(8 * (N / 8)) by ring]
  rw [show 8 * (N / 8) = N by
    simpa [mul_comm] using Int.ediv_mul_cancel hNdiv]
  simp [N, piEndpointPart, gaussA, gaussB]
  ring

theorem two_mul_gaussK_eq_eps_piEndpointPart_of_not_piBarDividesExact
    (z : GaussianInt) (hodd : gaussNormSq z % 2 = 1)
    (hbar : ¬ piBarDividesExact z) :
    2 * gaussK z = gaussEps z.1 * piEndpointPart z := by
  rcases z with ⟨a, b⟩
  have hodd' : (a ^ 2 + b ^ 2) % 2 = 1 := by
    simpa [gaussNormSq] using hodd
  have hsel := wronskianSelector_exists_of_not_piBarDividesExact a b hbar
  rw [gaussK_eq_neg_eps_mul_core_of_selector hodd' hsel]
  rw [← two_mul_neg_wronskianCore_eq_piEndpointPart a b hodd']
  ring

theorem not_piBarDividesExact_gaussMul_pi5_of_not {z : GaussianInt}
    (hbar : ¬ piBarDividesExact z) :
    ¬ piBarDividesExact (gaussMul pi5 z) := by
  rcases z with ⟨a, b⟩
  intro h
  apply hbar
  unfold piBarDividesExact at h ⊢
  simp [gaussMul, pi5] at h ⊢
  omega

@[simp] theorem gaussEps_gaussMul_pi5_fst (z : GaussianInt) :
    gaussEps (gaussMul pi5 z).1 = gaussEps z.1 := by
  rcases z with ⟨a, b⟩
  simp [gaussMul_pi5_left]

theorem gaussNormSq_gaussMul_pi5_mod_two {z : GaussianInt}
    (hodd : gaussNormSq z % 2 = 1) :
    gaussNormSq (gaussMul pi5 z) % 2 = 1 := by
  rw [gaussNormSq_mul, gaussNormSq_pi5]
  omega

theorem gaussK_pi5_second_order_of_norm_odd (z : GaussianInt)
    (hodd : gaussNormSq z % 2 = 1) :
    gaussK (gaussMul pi5 (gaussMul pi5 z)) =
      -6 * gaussK (gaussMul pi5 z) - 25 * gaussK z := by
  by_cases hbar : piBarDividesExact z
  · rw [gaussK_eq_zero_of_piBarDividesExact hbar,
      gaussK_gaussMul_pi5_eq_zero_of_piBarDividesExact hbar,
      gaussK_gaussMul_pi5_pi5_eq_zero_of_piBarDividesExact hbar]
    ring
  · have hbar1 : ¬ piBarDividesExact (gaussMul pi5 z) :=
      not_piBarDividesExact_gaussMul_pi5_of_not hbar
    have hbar2 : ¬ piBarDividesExact (gaussMul pi5 (gaussMul pi5 z)) :=
      not_piBarDividesExact_gaussMul_pi5_of_not hbar1
    have hodd1 : gaussNormSq (gaussMul pi5 z) % 2 = 1 :=
      gaussNormSq_gaussMul_pi5_mod_two hodd
    have hodd2 : gaussNormSq (gaussMul pi5 (gaussMul pi5 z)) % 2 = 1 :=
      gaussNormSq_gaussMul_pi5_mod_two hodd1
    have hK0 := two_mul_gaussK_eq_eps_piEndpointPart_of_not_piBarDividesExact
      z hodd hbar
    have hK1 := two_mul_gaussK_eq_eps_piEndpointPart_of_not_piBarDividesExact
      (gaussMul pi5 z) hodd1 hbar1
    have hK2 := two_mul_gaussK_eq_eps_piEndpointPart_of_not_piBarDividesExact
      (gaussMul pi5 (gaussMul pi5 z)) hodd2 hbar2
    have hK1' :
        2 * gaussK (gaussMul pi5 z) =
          gaussEps z.1 * piEndpointPart (gaussMul pi5 z) := by
      simpa using hK1
    have hK2' :
        2 * gaussK (gaussMul pi5 (gaussMul pi5 z)) =
          gaussEps z.1 * piEndpointPart (gaussMul pi5 (gaussMul pi5 z)) := by
      simpa using hK2
    have hrec := piEndpointPart_pi5_pi5 z
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
    calc
      2 * gaussK (gaussMul pi5 (gaussMul pi5 z))
          = gaussEps z.1 * piEndpointPart (gaussMul pi5 (gaussMul pi5 z)) := by
              exact hK2'
      _ = gaussEps z.1 *
            (-6 * piEndpointPart (gaussMul pi5 z) - 25 * piEndpointPart z) := by
              rw [hrec]
      _ = -6 * (gaussEps z.1 * piEndpointPart (gaussMul pi5 z)) -
            25 * (gaussEps z.1 * piEndpointPart z) := by ring
      _ = -6 * (2 * gaussK (gaussMul pi5 z)) - 25 * (2 * gaussK z) := by
              rw [← hK1', ← hK0]
      _ = 2 * (-6 * gaussK (gaussMul pi5 z) - 25 * gaussK z) := by ring

theorem normShellKSumByNorm_five_eq_pi_filter (M : ℕ) :
    normShellKSumByNorm (5 * M) =
      ∑ z ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussK z : ℤ) : ℚ) := by
  let S := normShellByNorm (5 * M)
  let W : GaussianInt → ℚ := fun z => ((gaussK z : ℤ) : ℚ)
  have hcover : ∀ z ∈ S, piDividesExact z ∨ piBarDividesExact z := by
    intro z hz
    have hz' := hz
    dsimp [S] at hz'
    rw [normShellByNorm, Finset.mem_filter] at hz'
    have hnorm : gaussNormSq z = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hz'.2
    apply pi_or_piBarDividesExact_of_norm_mod_five_zero
    rw [hnorm]
    omega
  have hpoint : ∀ z ∈ S, W z = if piDividesExact z then W z else 0 := by
    intro z hz
    rcases hcover z hz with hpi | hpibar
    · simp [W, hpi]
    · by_cases hpi : piDividesExact z
      · simp [W, hpi]
      · have hk0 : gaussK z = 0 := gaussK_eq_zero_of_piBarDividesExact hpibar
        simp [W, hpi, hk0]
  calc
    normShellKSumByNorm (5 * M)
        = ∑ z ∈ S, W z := by
            simp [normShellKSumByNorm, S, W]
    _ = ∑ z ∈ S, if piDividesExact z then W z else 0 := by
            apply Finset.sum_congr rfl
            intro z hz
            exact hpoint z hz
    _ = ∑ z ∈ S.filter piDividesExact, W z := by
            rw [← Finset.sum_filter]
    _ = ∑ z ∈ (normShellByNorm (5 * M)).filter piDividesExact,
        ((gaussK z : ℤ) : ℚ) := by
            simp [S, W]

theorem normShellKSumByNorm_five_eq_pi_sum (M : ℕ) :
    normShellKSumByNorm (5 * M) =
      ∑ z ∈ normShellByNorm M, ((gaussK (gaussMul pi5 z) : ℤ) : ℚ) := by
  rw [normShellKSumByNorm_five_eq_pi_filter,
    ← normShellKSumByNorm_pi_reindex]

theorem gaussConj_mem_normShellByNorm {M : ℕ} {z : GaussianInt}
    (hz : z ∈ normShellByNorm M) :
    gaussConj z ∈ normShellByNorm M := by
  rw [normShellByNorm, Finset.mem_filter] at hz ⊢
  rcases hz with ⟨_hbox, hnorm⟩
  have hnorm' : (gaussConj z).1 ^ 2 + (gaussConj z).2 ^ 2 = (M : ℤ) := by
    simpa [gaussConj] using hnorm
  have hbox := mem_normShellBoxByNorm_of_norm_eq (M := M) hnorm'
  constructor
  · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
  · exact hnorm'

@[simp] theorem gaussConj_gaussConj (z : GaussianInt) :
    gaussConj (gaussConj z) = z := by
  rcases z with ⟨a, b⟩
  simp [gaussConj]

theorem normShellK_pi_sum_recurrence_of_not_five_dvd
    (M : ℕ) (hoddM : ((M : ℤ) % 2) = 1) (h5M : ((M : ℤ) % 5) ≠ 0) :
    (∑ z ∈ normShellByNorm M, ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)) =
      -6 * normShellKSumByNorm M := by
  let F : GaussianInt → ℚ := fun z => ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)
  let G : GaussianInt → ℚ := fun z => ((gaussK z : ℤ) : ℚ)
  have hconj_sum : ∀ F' : GaussianInt → ℚ,
      (∑ z ∈ normShellByNorm M, F' (gaussConj z)) =
        ∑ z ∈ normShellByNorm M, F' z := by
    intro F'
    refine Finset.sum_bij'
      (fun z _hz => gaussConj z)
      (fun z _hz => gaussConj z)
      ?hi ?hj ?left ?right ?h
    · intro z hz
      exact gaussConj_mem_normShellByNorm hz
    · intro z hz
      exact gaussConj_mem_normShellByNorm hz
    · intro z hz
      simp
    · intro z hz
      simp
    · intro z hz
      rfl
  have hdouble : ∀ F' : GaussianInt → ℚ,
      2 * (∑ z ∈ normShellByNorm M, F' z) =
        ∑ z ∈ normShellByNorm M, (F' z + F' (gaussConj z)) := by
    intro F'
    calc
      2 * (∑ z ∈ normShellByNorm M, F' z)
          = (∑ z ∈ normShellByNorm M, F' z) +
              (∑ z ∈ normShellByNorm M, F' z) := by ring
      _ = (∑ z ∈ normShellByNorm M, F' z) +
              (∑ z ∈ normShellByNorm M, F' (gaussConj z)) := by
              rw [hconj_sum F']
      _ = ∑ z ∈ normShellByNorm M, (F' z + F' (gaussConj z)) := by
              rw [Finset.sum_add_distrib]
  have hpair_sum :
      (∑ z ∈ normShellByNorm M, (F z + F (gaussConj z))) =
        ∑ z ∈ normShellByNorm M, -6 * (G z + G (gaussConj z)) := by
    apply Finset.sum_congr rfl
    intro z hz
    rcases z with ⟨a, b⟩
    rw [normShellByNorm, Finset.mem_filter] at hz
    have hnorm : a ^ 2 + b ^ 2 = (M : ℤ) := by
      simpa [gaussNormSq] using hz.2
    have hodd : (a ^ 2 + b ^ 2) % 2 = 1 := by
      rw [hnorm]
      exact hoddM
    have h5 : (a ^ 2 + b ^ 2) % 5 ≠ 0 := by
      rw [hnorm]
      exact h5M
    have hrec := gaussK_pi5_conj_pair_recurrence a b hodd h5
    have hrecQ :
        ((gaussK (gaussMul pi5 (a,b)) : ℤ) : ℚ) +
            ((gaussK (gaussMul pi5 (a,-b)) : ℤ) : ℚ) =
          -6 * (((gaussK (a,b) : ℤ) : ℚ) +
            ((gaussK (a,-b) : ℤ) : ℚ)) := by
      exact_mod_cast hrec
    simpa only [F, G, gaussConj, gaussMul_pi5_left] using hrecQ
  have htwice :
      2 * (∑ z ∈ normShellByNorm M, F z) =
        2 * (-6 * ∑ z ∈ normShellByNorm M, G z) := by
    calc
      2 * (∑ z ∈ normShellByNorm M, F z)
          = ∑ z ∈ normShellByNorm M, (F z + F (gaussConj z)) := hdouble F
      _ = ∑ z ∈ normShellByNorm M, -6 * (G z + G (gaussConj z)) := hpair_sum
      _ = -6 * ∑ z ∈ normShellByNorm M, (G z + G (gaussConj z)) := by
          rw [← Finset.mul_sum]
      _ = -6 * (2 * ∑ z ∈ normShellByNorm M, G z) := by
          rw [← hdouble G]
      _ = 2 * (-6 * ∑ z ∈ normShellByNorm M, G z) := by ring
  have hmain :
      (∑ z ∈ normShellByNorm M, F z) =
        -6 * ∑ z ∈ normShellByNorm M, G z :=
    mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) htwice
  simpa [F, G, normShellKSumByNorm] using hmain

theorem normShellByNorm_pi_filter_sum_reindex
    (M : ℕ) (F : GaussianInt → ℚ) :
    (∑ z ∈ normShellByNorm M, F (gaussMul pi5 z)) =
      ∑ w ∈ (normShellByNorm (5 * M)).filter piDividesExact, F w := by
  refine Finset.sum_bij'
    (fun z _hz => gaussMul pi5 z)
    (fun w _hw => gaussPiDiv w)
    ?hi ?hj ?left ?right ?h
  · intro z hz
    rw [Finset.mem_filter]
    constructor
    · have hz' := hz
      rw [normShellByNorm, Finset.mem_filter] at hz'
      have hzNorm : gaussNormSq z = (M : ℤ) := by
        simpa [gaussNormSq] using hz'.2
      have hnorm : (gaussMul pi5 z).1 ^ 2 + (gaussMul pi5 z).2 ^ 2 =
          ((5 * M : ℕ) : ℤ) := by
        have hmul := gaussNormSq_mul pi5 z
        rw [gaussNormSq_pi5, hzNorm] at hmul
        simpa [gaussNormSq, Nat.cast_mul] using hmul
      have hbox := mem_normShellBoxByNorm_of_norm_eq (M := 5 * M) hnorm
      simp [normShellByNorm, hbox.1, hbox.2, hnorm]
    · exact piDividesExact_gaussMul_pi5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwShell, hwPi⟩
    have hwShell' := hwShell
    rw [normShellByNorm, Finset.mem_filter] at hwShell'
    have hwNorm : gaussNormSq w = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hwShell'.2
    have hright := gaussMul_pi5_gaussPiDiv_of_piDividesExact hwPi
    have hnormDiv : gaussNormSq (gaussPiDiv w) = (M : ℤ) := by
      have hnormEq := congrArg gaussNormSq hright
      rw [gaussNormSq_mul, gaussNormSq_pi5, hwNorm] at hnormEq
      apply mul_left_cancel₀ (show (5 : ℤ) ≠ 0 by norm_num)
      simpa [Nat.cast_mul] using hnormEq
    have hbox := mem_normShellBoxByNorm_of_norm_eq
      (M := M) (by simpa [gaussNormSq] using hnormDiv)
    rw [normShellByNorm, Finset.mem_filter]
    constructor
    · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
    · simpa [gaussNormSq] using hnormDiv
  · intro z hz
    exact gaussPiDiv_gaussMul_pi5 z
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact gaussMul_pi5_gaussPiDiv_of_piDividesExact hw.2
  · intro z hz
    rfl

theorem normShellK_pi_sum_five_eq_pi_pi_sum (M : ℕ) :
    (∑ z ∈ normShellByNorm (5 * M),
        ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)) =
      ∑ z ∈ normShellByNorm M,
        ((gaussK (gaussMul pi5 (gaussMul pi5 z)) : ℤ) : ℚ) := by
  let S := normShellByNorm (5 * M)
  let W : GaussianInt → ℚ := fun z => ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)
  have hcover : ∀ z ∈ S, piDividesExact z ∨ piBarDividesExact z := by
    intro z hz
    have hz' := hz
    dsimp [S] at hz'
    rw [normShellByNorm, Finset.mem_filter] at hz'
    have hnorm : gaussNormSq z = ((5 * M : ℕ) : ℤ) := by
      simpa [gaussNormSq] using hz'.2
    apply pi_or_piBarDividesExact_of_norm_mod_five_zero
    rw [hnorm]
    omega
  have hpoint : ∀ z ∈ S, W z = if piDividesExact z then W z else 0 := by
    intro z hz
    rcases hcover z hz with hpi | hpibar
    · simp [W, hpi]
    · by_cases hpi : piDividesExact z
      · simp [W, hpi]
      · have hk0 : gaussK (gaussMul pi5 z) = 0 :=
          gaussK_gaussMul_pi5_eq_zero_of_piBarDividesExact hpibar
        simp [W, hpi, hk0]
  calc
    (∑ z ∈ normShellByNorm (5 * M),
        ((gaussK (gaussMul pi5 z) : ℤ) : ℚ))
        = ∑ z ∈ S, W z := by
            simp [S, W]
    _ = ∑ z ∈ S, if piDividesExact z then W z else 0 := by
            apply Finset.sum_congr rfl
            intro z hz
            exact hpoint z hz
    _ = ∑ z ∈ S.filter piDividesExact, W z := by
            rw [← Finset.sum_filter]
    _ = ∑ z ∈ normShellByNorm M,
          W (gaussMul pi5 z) := by
            rw [← normShellByNorm_pi_filter_sum_reindex M W]
    _ = ∑ z ∈ normShellByNorm M,
        ((gaussK (gaussMul pi5 (gaussMul pi5 z)) : ℤ) : ℚ) := by
            simp [W]

theorem normShellK_pi_sum_second_recurrence
    (M : ℕ) (hoddM : ((M : ℤ) % 2) = 1) :
    (∑ z ∈ normShellByNorm M,
        ((gaussK (gaussMul pi5 (gaussMul pi5 z)) : ℤ) : ℚ)) =
      -6 * (∑ z ∈ normShellByNorm M,
        ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)) -
        25 * normShellKSumByNorm M := by
  calc
    (∑ z ∈ normShellByNorm M,
        ((gaussK (gaussMul pi5 (gaussMul pi5 z)) : ℤ) : ℚ))
        = ∑ z ∈ normShellByNorm M,
            (-6 * ((gaussK (gaussMul pi5 z) : ℤ) : ℚ) -
              25 * ((gaussK z : ℤ) : ℚ)) := by
            apply Finset.sum_congr rfl
            intro z hz
            have hz' := hz
            rw [normShellByNorm, Finset.mem_filter] at hz'
            have hnorm : gaussNormSq z = (M : ℤ) := by
              simpa [gaussNormSq] using hz'.2
            have hodd : gaussNormSq z % 2 = 1 := by
              rw [hnorm]
              exact hoddM
            have hrec := gaussK_pi5_second_order_of_norm_odd z hodd
            exact_mod_cast hrec
    _ = -6 * (∑ z ∈ normShellByNorm M,
          ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)) -
        25 * normShellKSumByNorm M := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          simp [normShellKSumByNorm]

theorem normShellKSumByNorm_five_mul_recurrence_of_not_five_dvd
    (M : ℕ) (hoddM : ((M : ℤ) % 2) = 1) (hM : M % 5 ≠ 0) :
    normShellKSumByNorm (5 * M) =
      -6 * normShellKSumByNorm M := by
  rw [normShellKSumByNorm_five_eq_pi_sum]
  exact normShellK_pi_sum_recurrence_of_not_five_dvd M hoddM (by omega)

theorem normShellKSumByNorm_five_mul_recurrence_of_five_dvd
    (M : ℕ) (hoddM : ((M : ℤ) % 2) = 1) (hM : M % 5 = 0) :
    normShellKSumByNorm (5 * M) =
      -6 * normShellKSumByNorm M - 25 * normShellKSumByNorm (M / 5) := by
  have hdiv : 5 ∣ M := Nat.dvd_of_mod_eq_zero hM
  have hMmul : 5 * (M / 5) = M := Nat.mul_div_cancel' hdiv
  have hoddDiv : (((M / 5 : ℕ) : ℤ) % 2) = 1 := by
    have hcast : (M : ℤ) = 5 * ((M / 5 : ℕ) : ℤ) := by
      exact_mod_cast hMmul.symm
    omega
  calc
    normShellKSumByNorm (5 * M)
        = ∑ z ∈ normShellByNorm M,
            ((gaussK (gaussMul pi5 z) : ℤ) : ℚ) := by
            rw [normShellKSumByNorm_five_eq_pi_sum]
    _ = ∑ z ∈ normShellByNorm (5 * (M / 5)),
            ((gaussK (gaussMul pi5 z) : ℤ) : ℚ) := by
            rw [hMmul]
    _ = ∑ z ∈ normShellByNorm (M / 5),
          ((gaussK (gaussMul pi5 (gaussMul pi5 z)) : ℤ) : ℚ) := by
          rw [normShellK_pi_sum_five_eq_pi_pi_sum]
    _ = -6 * (∑ z ∈ normShellByNorm (M / 5),
          ((gaussK (gaussMul pi5 z) : ℤ) : ℚ)) -
        25 * normShellKSumByNorm (M / 5) := by
          rw [normShellK_pi_sum_second_recurrence (M / 5) hoddDiv]
    _ = -6 * normShellKSumByNorm M - 25 * normShellKSumByNorm (M / 5) := by
          rw [← normShellKSumByNorm_five_eq_pi_sum (M / 5), hMmul]

theorem normShellByNorm_four_mul_add_one_eq_fullNormShell (N : ℕ) :
    normShellByNorm (4 * N + 1) = fullNormShell N := by
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rw [normShellByNorm, Finset.mem_filter] at hz
    rcases hz with ⟨_hbox, hnorm⟩
    have hnorm' : z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 := by
      have hcast : (((4 * N + 1 : ℕ) : ℤ) = 4 * (N : ℤ) + 1) := by
        norm_num
      rwa [hcast] at hnorm
    have hbox : z.1 ∈ normShellBox N ∧ z.2 ∈ normShellBox N := by
      have hA_sq : z.1 ^ 2 ≤ 4 * (N : ℤ) + 1 := by
        have hB : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
        nlinarith
      have hB_sq : z.2 ^ 2 ≤ 4 * (N : ℤ) + 1 := by
        have hA : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
        nlinarith
      constructor
      · simp [normShellBox]
        constructor
        · by_contra hlt
          push_neg at hlt
          nlinarith
        · by_contra hgt
          push_neg at hgt
          nlinarith
      · simp [normShellBox]
        constructor
        · by_contra hlt
          push_neg at hlt
          nlinarith
        · by_contra hgt
          push_neg at hgt
          nlinarith
    simp [fullNormShell, hbox.1, hbox.2, hnorm']
  · intro hz
    rw [fullNormShell, Finset.mem_filter] at hz
    rcases hz with ⟨_hbox, hnorm⟩
    have hnorm' : z.1 ^ 2 + z.2 ^ 2 = ((4 * N + 1 : ℕ) : ℤ) := by
      have hcast : (((4 * N + 1 : ℕ) : ℤ) = 4 * (N : ℤ) + 1) := by
        norm_num
      rwa [hcast]
    have hbox := mem_normShellBoxByNorm_of_norm_eq (M := 4 * N + 1) hnorm'
    simp [normShellByNorm, hbox.1, hbox.2, hnorm']

theorem normShellHSumByNorm_four_mul_add_one (N : ℕ) :
    normShellHSumByNorm (4 * N + 1) =
      ∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ) := by
  simp [normShellHSumByNorm, normShellByNorm_four_mul_add_one_eq_fullNormShell]

theorem normShellKSumByNorm_four_mul_add_one (N : ℕ) :
    normShellKSumByNorm (4 * N + 1) = fullNormShellKSum N := by
  simp [normShellKSumByNorm, fullNormShellKSum,
    normShellByNorm_four_mul_add_one_eq_fullNormShell]

def pentagonalSectorInverse (z : GaussianInt) : ℤ × ℤ :=
  (((-z.1 - 3 * z.2 + 3) / 10), ((3 * z.1 - z.2 + 1) / 10))

def pentagonalSelectedRotation (z : GaussianInt) : Fin 4 :=
  if (-z.1 - 3 * z.2) % 5 = 2 then ⟨0, by norm_num⟩
  else if (-3 * z.1 + z.2) % 5 = 2 then ⟨1, by norm_num⟩
  else if (z.1 + 3 * z.2) % 5 = 2 then ⟨2, by norm_num⟩
  else ⟨3, by norm_num⟩

def pentagonalSelectedInverseRotation (z : GaussianInt) : Fin 4 :=
  match (pentagonalSelectedRotation z).1 with
  | 0 => ⟨0, by norm_num⟩
  | 1 => ⟨3, by norm_num⟩
  | 2 => ⟨2, by norm_num⟩
  | _ => ⟨1, by norm_num⟩

def pentagonalSectorRepresentative (z : GaussianInt) : GaussianInt :=
  gaussUnitRotate (pentagonalSelectedRotation z) z

noncomputable def pentagonalUnitOrbitDomain (N : ℕ) : Finset (Fin 4 × GaussianInt) :=
  (Finset.univ : Finset (Fin 4)).product (pentagonalSector N)

def pentagonalUnitOrbitPoint (x : Fin 4 × GaussianInt) : GaussianInt :=
  gaussUnitRotate x.1 x.2

noncomputable def pentagonalUnitOrbitImage (N : ℕ) : Finset GaussianInt :=
  (pentagonalUnitOrbitDomain N).image pentagonalUnitOrbitPoint

def pentagonalFullShellInverse (z : GaussianInt) : Fin 4 × GaussianInt :=
  (pentagonalSelectedInverseRotation z, pentagonalSectorRepresentative z)

def jacobiOrbitPoint (i : Fin 4) (rs : ℕ × ℕ) : GaussianInt :=
  let z := jacobiToGauss rs.1 rs.2
  match i.1 with
  | 0 => z
  | 1 => (z.2, z.1)
  | 2 => (-z.2, -z.1)
  | _ => (-z.1, -z.2)

def jacobiOrbitDomain (N : ℕ) : Finset (Fin 4 × (ℕ × ℕ)) :=
  (Finset.univ : Finset (Fin 4)).product (jacobiShellPairs N)

def oddAbsIndex (x : ℤ) : ℕ :=
  (x.natAbs - 1) / 2

def fullShellInversePair (z : GaussianInt) : ℕ × ℕ :=
  (oddAbsIndex (z.1 + z.2), oddAbsIndex (z.1 - z.2))

def fullShellInverseSign (z : GaussianInt) : Fin 4 :=
  if 0 < z.1 - z.2 then
    if 0 < z.1 + z.2 then ⟨0, by norm_num⟩ else ⟨2, by norm_num⟩
  else
    if 0 < z.1 + z.2 then ⟨1, by norm_num⟩ else ⟨3, by norm_num⟩

def fullShellInverse (z : GaussianInt) : Fin 4 × (ℕ × ℕ) :=
  (fullShellInverseSign z, fullShellInversePair z)

theorem mem_normShellBox_of_norm_eq {N : ℕ} {A B : ℤ}
    (h : A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1) :
    A ∈ normShellBox N ∧ B ∈ normShellBox N := by
  have hA_sq : A ^ 2 ≤ 4 * (N : ℤ) + 1 := by
    have hB : 0 ≤ B ^ 2 := sq_nonneg B
    nlinarith
  have hB_sq : B ^ 2 ≤ 4 * (N : ℤ) + 1 := by
    have hA : 0 ≤ A ^ 2 := sq_nonneg A
    nlinarith
  constructor
  · simp [normShellBox]
    constructor
    · by_contra hlt
      push_neg at hlt
      nlinarith
    · by_contra hgt
      push_neg at hgt
      nlinarith
  · simp [normShellBox]
    constructor
    · by_contra hlt
      push_neg at hlt
      nlinarith
    · by_contra hgt
      push_neg at hgt
      nlinarith

theorem pentagonalToGauss_mem_pentagonalSector {N : ℕ} {kl : ℤ × ℤ}
    (hkl : kl ∈ pentagonalShellPairs N) :
    pentagonalToGauss kl.1 kl.2 ∈ pentagonalSector N := by
  rcases kl with ⟨k, l⟩
  rw [pentagonalShellPairs, Finset.mem_filter] at hkl
  have hsum : pentagonal014Exp k + pentagonal023Exp l = N := hkl.2
  have hnorm : (pentagonalToGauss k l).1 ^ 2 + (pentagonalToGauss k l).2 ^ 2 =
      4 * (N : ℤ) + 1 := by
    simpa [gaussNormSq] using pentagonalToGauss_norm_of_exp_sum hsum
  have hbox := mem_normShellBox_of_norm_eq (N := N) hnorm
  have hfull : pentagonalToGauss k l ∈ fullNormShell N := by
    simp [fullNormShell, hbox.1, hbox.2, hnorm]
  have hsel := pentagonalToGauss_selector k l
  rw [pentagonalSector, Finset.mem_filter]
  constructor
  · exact hfull
  · constructor
    · rw [hsel.1]
      omega
    · rw [hsel.2]
      omega

@[simp] theorem pentagonalSectorInverse_pentagonalToGauss (k l : ℤ) :
    pentagonalSectorInverse (pentagonalToGauss k l) = (k, l) := by
  have hsel := pentagonalToGauss_selector k l
  ext
  · unfold pentagonalSectorInverse
    rw [hsel.1]
    rw [show (10 * k - 3 + 3) = 10 * k by ring]
    exact Int.mul_ediv_cancel_left k (by norm_num : (10 : ℤ) ≠ 0)
  · unfold pentagonalSectorInverse
    rw [hsel.2]
    rw [show (10 * l - 1 + 1) = 10 * l by ring]
    exact Int.mul_ediv_cancel_left l (by norm_num : (10 : ℤ) ≠ 0)

theorem gaussian_eq_of_pentagonal_linear_eq {z w : GaussianInt}
    (hx : -z.1 - 3 * z.2 = -w.1 - 3 * w.2)
    (hy : 3 * z.1 - z.2 = 3 * w.1 - w.2) :
    z = w := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  ext <;> omega

theorem jacobiOrbitPoint_norm (i : Fin 4) (rs : ℕ × ℕ) :
    (jacobiOrbitPoint i rs).1 ^ 2 + (jacobiOrbitPoint i rs).2 ^ 2 =
      gaussNormSq (jacobiToGauss rs.1 rs.2) := by
  fin_cases i <;> simp [jacobiOrbitPoint, gaussNormSq] <;> ring

theorem jacobiOrbitPoint_mem_fullNormShell (N : ℕ) (x : Fin 4 × (ℕ × ℕ))
    (hx : x ∈ jacobiOrbitDomain N) :
    jacobiOrbitPoint x.1 x.2 ∈ fullNormShell N := by
  rcases x with ⟨i, rs⟩
  rcases rs with ⟨r, s⟩
  have hxpair : (r, s) ∈ jacobiShellPairs N := by
    simpa [jacobiOrbitDomain] using hx
  rw [jacobiShellPairs, Finset.mem_filter] at hxpair
  have htri : triangularIndex r + triangularIndex s = N := hxpair.2
  have hnorm : (jacobiOrbitPoint i (r, s)).1 ^ 2 +
      (jacobiOrbitPoint i (r, s)).2 ^ 2 = 4 * (N : ℤ) + 1 := by
    rw [jacobiOrbitPoint_norm, jacobiToGauss_norm]
    exact_mod_cast congrArg (fun t : ℕ => 4 * t + 1) htri
  have hbox := mem_normShellBox_of_norm_eq (N := N) hnorm
  simp [fullNormShell, hbox.1, hbox.2, hnorm]

@[simp] theorem gaussH_neg_left (a b : ℤ) :
    gaussH (-a,b) = gaussH (a,b) := by
  simp [gaussH]

@[simp] theorem gaussH_neg_right (a b : ℤ) :
    gaussH (a,-b) = gaussH (a,b) := by
  simp [gaussH]

theorem gaussH_swap_of_norm_odd {a b : ℤ}
    (hodd : (a ^ 2 + b ^ 2) % 2 = 1) :
    gaussH (b,a) = gaussH (a,b) := by
  have hopp : gaussEps b = -gaussEps a := gaussEps_opposite_of_norm_odd hodd
  simp [gaussH, hopp]
  ring

theorem jacobiOrbitPoint_gaussH (i : Fin 4) (rs : ℕ × ℕ) :
    gaussH (jacobiOrbitPoint i rs) = gaussH (jacobiToGauss rs.1 rs.2) := by
  rcases rs with ⟨r, s⟩
  have hodd : ((jacobiToGauss r s).1 ^ 2 + (jacobiToGauss r s).2 ^ 2) % 2 = 1 := by
    rw [← gaussNormSq, jacobiToGauss_norm]
    omega
  fin_cases i
  · simp [jacobiOrbitPoint]
  · simpa [jacobiOrbitPoint] using
      gaussH_swap_of_norm_odd (a := (jacobiToGauss r s).1)
        (b := (jacobiToGauss r s).2) hodd
  · simpa [jacobiOrbitPoint] using
      gaussH_swap_of_norm_odd (a := (jacobiToGauss r s).1)
        (b := (jacobiToGauss r s).2) hodd
  · simp [jacobiOrbitPoint]

theorem int_natAbs_mod_two_of_odd {x : ℤ} (hodd : x % 2 = 1) :
    x.natAbs % 2 = 1 := by
  rcases Int.natAbs_eq x with hx | hx
  · rw [hx] at hodd
    exact_mod_cast hodd
  · rw [hx] at hodd
    have h : ((x.natAbs : ℤ) % 2 = 1) := by omega
    exact_mod_cast h

theorem two_mul_oddAbsIndex_add_one {x : ℤ} (hodd : x % 2 = 1) :
    2 * ((oddAbsIndex x : ℕ) : ℤ) + 1 = (x.natAbs : ℤ) := by
  have hn : x.natAbs % 2 = 1 := int_natAbs_mod_two_of_odd hodd
  have hnat : 2 * ((x.natAbs - 1) / 2) + 1 = x.natAbs := by omega
  exact_mod_cast hnat

theorem oddAbsIndex_of_pos_odd (n : ℕ) :
    oddAbsIndex (2 * (n : ℤ) + 1) = n := by
  unfold oddAbsIndex
  have hnat : (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 := by
    have hnatInt : (((2 * (n : ℤ) + 1).natAbs : ℕ) : ℤ) =
        2 * (n : ℤ) + 1 := by
      exact Int.natAbs_of_nonneg (by omega)
    omega
  rw [hnat]
  omega

theorem oddAbsIndex_of_neg_odd (n : ℕ) :
    oddAbsIndex (-(2 * (n : ℤ) + 1)) = n := by
  unfold oddAbsIndex
  have hnat : (-(2 * (n : ℤ) + 1)).natAbs = 2 * n + 1 := by
    have hnatInt : (((-(2 * (n : ℤ) + 1)).natAbs : ℕ) : ℤ) =
        2 * (n : ℤ) + 1 := by
      rw [Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (by omega)
    omega
  rw [hnat]
  omega

theorem oddAbsIndex_square_formula {x : ℤ} (hodd : x % 2 = 1) :
    8 * (triangularIndex (oddAbsIndex x) : ℤ) + 1 = x ^ 2 := by
  let n := oddAbsIndex x
  have h2n : 2 * (n : ℤ) + 1 = (x.natAbs : ℤ) :=
    two_mul_oddAbsIndex_add_one hodd
  have htri := two_mul_int_triangularIndex n
  calc
    8 * (triangularIndex n : ℤ) + 1
        = 4 * (2 * (triangularIndex n : ℤ)) + 1 := by ring
    _ = 4 * ((n : ℤ) * ((n : ℤ) + 1)) + 1 := by rw [htri]
    _ = (2 * (n : ℤ) + 1) ^ 2 := by ring
    _ = ((x.natAbs : ℤ)) ^ 2 := by rw [h2n]
    _ = x ^ 2 := by
      simp [pow_two]

theorem rs_odd_of_norm_shell {N : ℕ} {A B : ℤ}
    (h : A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1) :
    (A - B) % 2 = 1 ∧ (A + B) % 2 = 1 := by
  have hodd : (A ^ 2 + B ^ 2) % 2 = 1 := by
    rw [h]
    omega
  let qa := A / 2
  let qb := B / 2
  let ra := A % 2
  let rb := B % 2
  have hra_nonneg : 0 ≤ ra := Int.emod_nonneg A (by norm_num : (2 : ℤ) ≠ 0)
  have hra_lt : ra < 2 := Int.emod_lt_of_pos A (by norm_num : (0 : ℤ) < 2)
  have hrb_nonneg : 0 ≤ rb := Int.emod_nonneg B (by norm_num : (2 : ℤ) ≠ 0)
  have hrb_lt : rb < 2 := Int.emod_lt_of_pos B (by norm_num : (0 : ℤ) < 2)
  have ha : A = 2 * qa + ra := by
    calc
      A = 2 * (A / 2) + A % 2 := by rw [Int.mul_ediv_add_emod]
      _ = 2 * qa + ra := by rfl
  have hb : B = 2 * qb + rb := by
    calc
      B = 2 * (B / 2) + B % 2 := by rw [Int.mul_ediv_add_emod]
      _ = 2 * qb + rb := by rfl
  rw [ha, hb] at hodd ⊢
  interval_cases ra <;> interval_cases rb <;> simp at hodd ⊢
  all_goals try ring_nf at hodd
  all_goals omega

theorem pentagonalToGauss_pentagonalSectorInverse {N : ℕ} {z : GaussianInt}
    (hz : z ∈ pentagonalSector N) :
    pentagonalToGauss (pentagonalSectorInverse z).1 (pentagonalSectorInverse z).2 = z := by
  rcases z with ⟨A, B⟩
  rw [pentagonalSector, Finset.mem_filter] at hz
  rcases hz with ⟨hfull, hsec⟩
  rw [fullNormShell, Finset.mem_filter] at hfull
  have hnorm : A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 := hfull.2
  have hRodd : (A - B) % 2 = 1 := (rs_odd_of_norm_shell hnorm).1
  have hSodd : (A + B) % 2 = 1 := (rs_odd_of_norm_shell hnorm).2
  let x : ℤ := -A - 3 * B
  let y : ℤ := 3 * A - B
  have hx5 : x % 5 = 2 := by simpa [x] using hsec.1
  have hy5 : y % 5 = 4 := by simpa [y] using hsec.2
  have hx2 : x % 2 = 1 := by
    dsimp [x] at *
    omega
  have hy2 : y % 2 = 1 := by
    dsimp [y] at *
    omega
  have hxdiv : (10 : ℤ) ∣ x + 3 := by omega
  have hydiv : (10 : ℤ) ∣ y + 1 := by omega
  let k : ℤ := (x + 3) / 10
  let l : ℤ := (y + 1) / 10
  have hk : 10 * k - 3 = x := by
    have hmul : k * 10 = x + 3 := by
      simpa [k] using Int.ediv_mul_cancel hxdiv
    omega
  have hl : 10 * l - 1 = y := by
    have hmul : l * 10 = y + 1 := by
      simpa [l] using Int.ediv_mul_cancel hydiv
    omega
  change pentagonalToGauss k l = (A, B)
  apply gaussian_eq_of_pentagonal_linear_eq
  · rw [(pentagonalToGauss_selector k l).1, hk]
  · rw [(pentagonalToGauss_selector k l).2, hl]

theorem pentagonalSectorPred_of_rot0_selector {a b : ℤ}
    (h0 : (-a - 3 * b) % 5 = 2) :
    pentagonalSectorPred (a,b) := by
  unfold pentagonalSectorPred
  constructor
  · exact h0
  · omega

theorem pentagonalSectorPred_of_rot1_selector {a b : ℤ}
    (h1 : (-3 * a + b) % 5 = 2) :
    pentagonalSectorPred (-b,a) := by
  unfold pentagonalSectorPred
  constructor <;> omega

theorem pentagonalSectorPred_of_rot2_selector {a b : ℤ}
    (h2 : (a + 3 * b) % 5 = 2) :
    pentagonalSectorPred (-a,-b) := by
  unfold pentagonalSectorPred
  constructor <;> omega

theorem pentagonalSectorPred_of_rot3_selector {a b : ℤ}
    (h3 : (3 * a - b) % 5 = 2) :
    pentagonalSectorPred (b,-a) := by
  unfold pentagonalSectorPred
  constructor <;> omega

theorem gaussK_eq_zero_of_no_pentagonalSector_rotation {a b : ℤ}
    (h0 : ¬ pentagonalSectorPred (a,b))
    (h1 : ¬ pentagonalSectorPred (-b,a))
    (h2 : ¬ pentagonalSectorPred (-a,-b))
    (h3 : ¬ pentagonalSectorPred (b,-a)) :
    gaussK (a,b) = 0 := by
  apply gaussK_eq_zero_of_no_selector
  · intro hs
    exact h0 (pentagonalSectorPred_of_rot0_selector hs)
  · intro hs
    exact h1 (pentagonalSectorPred_of_rot1_selector hs)
  · intro hs
    exact h2 (pentagonalSectorPred_of_rot2_selector hs)
  · intro hs
    exact h3 (pentagonalSectorPred_of_rot3_selector hs)

theorem gaussUnitRotate_norm_eq (i : Fin 4) (z : GaussianInt) :
    (gaussUnitRotate i z).1 ^ 2 + (gaussUnitRotate i z).2 ^ 2 =
      z.1 ^ 2 + z.2 ^ 2 := by
  rcases z with ⟨a, b⟩
  fin_cases i <;> simp [gaussUnitRotate] <;> ring

theorem gaussUnitRotate_mem_fullNormShell {N : ℕ} {z : GaussianInt}
    (hz : z ∈ fullNormShell N) (i : Fin 4) :
    gaussUnitRotate i z ∈ fullNormShell N := by
  rw [fullNormShell, Finset.mem_filter] at hz ⊢
  rcases hz with ⟨_hbox, hnorm⟩
  have hnorm' : (gaussUnitRotate i z).1 ^ 2 + (gaussUnitRotate i z).2 ^ 2 =
      4 * (N : ℤ) + 1 := by
    rw [gaussUnitRotate_norm_eq, hnorm]
  have hbox := mem_normShellBox_of_norm_eq (N := N) hnorm'
  constructor
  · exact Finset.mem_product.mpr ⟨hbox.1, hbox.2⟩
  · exact hnorm'







theorem pentagonalUnitOrbitPoint_mem_fullNormShell {N : ℕ}
    {x : Fin 4 × GaussianInt} (hx : x ∈ pentagonalUnitOrbitDomain N) :
    pentagonalUnitOrbitPoint x ∈ fullNormShell N := by
  rcases x with ⟨i, z⟩
  have hzsector : z ∈ pentagonalSector N := by
    simpa [pentagonalUnitOrbitDomain] using hx
  rw [pentagonalSector, Finset.mem_filter] at hzsector
  exact gaussUnitRotate_mem_fullNormShell hzsector.1 i

theorem pentagonalUnitOrbitImage_subset_fullNormShell (N : ℕ) :
    pentagonalUnitOrbitImage N ⊆ fullNormShell N := by
  intro z hz
  rw [pentagonalUnitOrbitImage] at hz
  rcases Finset.mem_image.mp hz with ⟨x, hx, hxz⟩
  rw [← hxz]
  exact pentagonalUnitOrbitPoint_mem_fullNormShell hx

theorem mem_pentagonalUnitOrbitImage_of_sector_rot0 {N : ℕ} {a b : ℤ}
    (hz : (a,b) ∈ fullNormShell N)
    (hsec : pentagonalSectorPred (a,b)) :
    (a,b) ∈ pentagonalUnitOrbitImage N := by
  rw [pentagonalUnitOrbitImage, Finset.mem_image]
  refine ⟨(⟨0, by norm_num⟩, (a,b)), ?_, ?_⟩
  · simp [pentagonalUnitOrbitDomain, pentagonalSector, hz, hsec]
  · simp [pentagonalUnitOrbitPoint, gaussUnitRotate]

theorem mem_pentagonalUnitOrbitImage_of_sector_rot1 {N : ℕ} {a b : ℤ}
    (hz : (a,b) ∈ fullNormShell N)
    (hsec : pentagonalSectorPred (-b,a)) :
    (a,b) ∈ pentagonalUnitOrbitImage N := by
  have hfull : (-b,a) ∈ fullNormShell N := by
    simpa [gaussUnitRotate] using
      (gaussUnitRotate_mem_fullNormShell hz ⟨1, by norm_num⟩)
  rw [pentagonalUnitOrbitImage, Finset.mem_image]
  refine ⟨(⟨3, by norm_num⟩, (-b,a)), ?_, ?_⟩
  · simp [pentagonalUnitOrbitDomain, pentagonalSector, hfull, hsec]
  · simp [pentagonalUnitOrbitPoint, gaussUnitRotate]

theorem mem_pentagonalUnitOrbitImage_of_sector_rot2 {N : ℕ} {a b : ℤ}
    (hz : (a,b) ∈ fullNormShell N)
    (hsec : pentagonalSectorPred (-a,-b)) :
    (a,b) ∈ pentagonalUnitOrbitImage N := by
  have hfull : (-a,-b) ∈ fullNormShell N := by
    simpa [gaussUnitRotate] using
      (gaussUnitRotate_mem_fullNormShell hz ⟨2, by norm_num⟩)
  rw [pentagonalUnitOrbitImage, Finset.mem_image]
  refine ⟨(⟨2, by norm_num⟩, (-a,-b)), ?_, ?_⟩
  · simp [pentagonalUnitOrbitDomain, pentagonalSector, hfull, hsec]
  · simp [pentagonalUnitOrbitPoint, gaussUnitRotate]

theorem mem_pentagonalUnitOrbitImage_of_sector_rot3 {N : ℕ} {a b : ℤ}
    (hz : (a,b) ∈ fullNormShell N)
    (hsec : pentagonalSectorPred (b,-a)) :
    (a,b) ∈ pentagonalUnitOrbitImage N := by
  have hfull : (b,-a) ∈ fullNormShell N := by
    simpa [gaussUnitRotate] using
      (gaussUnitRotate_mem_fullNormShell hz ⟨3, by norm_num⟩)
  rw [pentagonalUnitOrbitImage, Finset.mem_image]
  refine ⟨(⟨1, by norm_num⟩, (b,-a)), ?_, ?_⟩
  · simp [pentagonalUnitOrbitDomain, pentagonalSector, hfull, hsec]
  · simp [pentagonalUnitOrbitPoint, gaussUnitRotate]

theorem gaussK_eq_zero_of_fullNormShell_not_pentagonalUnitOrbitImage {N : ℕ}
    {z : GaussianInt} (hz : z ∈ fullNormShell N)
    (hnot : z ∉ pentagonalUnitOrbitImage N) :
    gaussK z = 0 := by
  rcases z with ⟨a, b⟩
  apply gaussK_eq_zero_of_no_pentagonalSector_rotation
  · intro hsec
    exact hnot (mem_pentagonalUnitOrbitImage_of_sector_rot0 hz hsec)
  · intro hsec
    exact hnot (mem_pentagonalUnitOrbitImage_of_sector_rot1 hz hsec)
  · intro hsec
    exact hnot (mem_pentagonalUnitOrbitImage_of_sector_rot2 hz hsec)
  · intro hsec
    exact hnot (mem_pentagonalUnitOrbitImage_of_sector_rot3 hz hsec)





theorem pentagonalFullShellInverse_unitOrbitPoint {N : ℕ}
    {x : Fin 4 × GaussianInt} (hx : x ∈ pentagonalUnitOrbitDomain N) :
    pentagonalFullShellInverse (pentagonalUnitOrbitPoint x) = x := by
  rcases x with ⟨i, z⟩
  rcases z with ⟨a, b⟩
  have hzsector : (a,b) ∈ pentagonalSector N := by
    simpa [pentagonalUnitOrbitDomain] using hx
  rw [pentagonalSector, Finset.mem_filter] at hzsector
  have hfull : (a,b) ∈ fullNormShell N := hzsector.1
  have hpred : pentagonalSectorPred (a,b) := hzsector.2
  unfold pentagonalSectorPred at hpred
  have h0 : (-a - 3 * b) % 5 = 2 := hpred.1
  have hy : (3 * a - b) % 5 = 4 := hpred.2
  fin_cases i
  · simp [pentagonalFullShellInverse, pentagonalUnitOrbitPoint,
      pentagonalSectorRepresentative, pentagonalSelectedInverseRotation,
      pentagonalSelectedRotation, gaussUnitRotate, h0]
  · have hnot0 : ¬ (b - 3 * a) % 5 = 2 := by
      omega
    have hnot1 : ¬ (3 * b + a) % 5 = 2 := by
      omega
    have hnot2 : ¬ (-b + 3 * a) % 5 = 2 := by omega
    simp [pentagonalFullShellInverse, pentagonalUnitOrbitPoint,
      pentagonalSectorRepresentative, pentagonalSelectedInverseRotation,
      pentagonalSelectedRotation, gaussUnitRotate, hnot0, hnot1, hnot2]
  · have hnot0 : ¬ (a + 3 * b) % 5 = 2 := by omega
    have hnot1 : ¬ (3 * a + -b) % 5 = 2 := by omega
    have h2 : (-a + -(3 * b)) % 5 = 2 := by omega
    simp [pentagonalFullShellInverse, pentagonalUnitOrbitPoint,
      pentagonalSectorRepresentative, pentagonalSelectedInverseRotation,
      pentagonalSelectedRotation, gaussUnitRotate, hnot0, hnot1, h2]
  · have hnot0 : ¬ (-b + 3 * a) % 5 = 2 := by omega
    have h1 : (-(3 * b) + -a) % 5 = 2 := by omega
    simp [pentagonalFullShellInverse, pentagonalUnitOrbitPoint,
      pentagonalSectorRepresentative, pentagonalSelectedInverseRotation,
      pentagonalSelectedRotation, gaussUnitRotate, hnot0, h1]

theorem pentagonalUnitOrbitImage_sum_eq_unitOrbitDomain_sum (N : ℕ) :
    (∑ z ∈ pentagonalUnitOrbitImage N, ((gaussK z : ℤ) : ℚ)) =
      ∑ x ∈ pentagonalUnitOrbitDomain N,
        ((gaussK (pentagonalUnitOrbitPoint x) : ℤ) : ℚ) := by
  unfold pentagonalUnitOrbitImage
  rw [Finset.sum_image]
  intro x hx y hy hxy
  have h := congrArg pentagonalFullShellInverse hxy
  rw [pentagonalFullShellInverse_unitOrbitPoint hx,
    pentagonalFullShellInverse_unitOrbitPoint hy] at h
  exact h

theorem fullNormShellKSum_eq_pentagonalUnitOrbitImage_sum (N : ℕ) :
    fullNormShellKSum N =
      ∑ z ∈ pentagonalUnitOrbitImage N, ((gaussK z : ℤ) : ℚ) := by
  unfold fullNormShellKSum
  have hsub : pentagonalUnitOrbitImage N ⊆ fullNormShell N :=
    pentagonalUnitOrbitImage_subset_fullNormShell N
  have hsum :
      (∑ z ∈ pentagonalUnitOrbitImage N, ((gaussK z : ℤ) : ℚ)) =
        ∑ z ∈ fullNormShell N, ((gaussK z : ℤ) : ℚ) := by
    apply Finset.sum_subset hsub
    intro z hzfull hznot
    have hz0 := gaussK_eq_zero_of_fullNormShell_not_pentagonalUnitOrbitImage hzfull hznot
    simp [hz0]
  exact hsum.symm



theorem pentagonalUnitOrbitDomain_sum_eq_four_pentagonalSector_sum_gaussK (N : ℕ) :
    (∑ x ∈ pentagonalUnitOrbitDomain N,
        ((gaussK (pentagonalUnitOrbitPoint x) : ℤ) : ℚ)) =
      4 * ∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ) := by
  calc
    (∑ x ∈ pentagonalUnitOrbitDomain N,
        ((gaussK (pentagonalUnitOrbitPoint x) : ℤ) : ℚ))
        = ∑ i : Fin 4, ∑ z ∈ pentagonalSector N,
            ((gaussK (gaussUnitRotate i z) : ℤ) : ℚ) := by
            simp [pentagonalUnitOrbitDomain, pentagonalUnitOrbitPoint,
              Finset.sum_product]
    _ = ∑ z ∈ pentagonalSector N, ∑ i : Fin 4,
            ((gaussK (gaussUnitRotate i z) : ℤ) : ℚ) := by
            rw [Finset.sum_comm]
    _ = ∑ z ∈ pentagonalSector N, 4 * ((gaussK z : ℤ) : ℚ) := by
            apply Finset.sum_congr rfl
            intro z hz
            rcases z with ⟨a, b⟩
            rw [Fin.sum_univ_four]
            simp [gaussUnitRotate]
            ring
    _ = 4 * ∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ) := by
            rw [Finset.mul_sum]

theorem fullNormShellKSum_eq_four_pentagonalSector_sum_gaussK (N : ℕ) :
    fullNormShellKSum N =
      4 * ∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ) := by
  rw [fullNormShellKSum_eq_pentagonalUnitOrbitImage_sum,
    pentagonalUnitOrbitImage_sum_eq_unitOrbitDomain_sum]
  exact pentagonalUnitOrbitDomain_sum_eq_four_pentagonalSector_sum_gaussK N

theorem pentagonalSector_sum_gaussK_eq_fullNormShellKSum_div (N : ℕ) :
    (∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ)) =
      fullNormShellKSum N / 4 := by
  have h := fullNormShellKSum_eq_four_pentagonalSector_sum_gaussK N
  calc
    (∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ))
        = (4 * ∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ)) / 4 := by ring
    _ = fullNormShellKSum N / 4 := by rw [← h]



theorem normShellBox_sum_gaussK_eq_gaussH_of_t0 (N : ℕ) (A : ℤ)
    (h5N : (4 * (N : ℤ) + 1) % 5 ≠ 0) :
    (∑ B ∈ normShellBox N,
        if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
          ((gaussK (A,B) : ℤ) : ℚ)
        else 0) =
      ∑ B ∈ normShellBox N,
        if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
          ((gaussH (A,B) : ℤ) : ℚ)
        else 0 := by
  let FK : ℤ → ℚ := fun B =>
    if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
      ((gaussK (A,B) : ℤ) : ℚ)
    else 0
  let FH : ℤ → ℚ := fun B =>
    if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
      ((gaussH (A,B) : ℤ) : ℚ)
    else 0
  have hneg_sum : ∀ F : ℤ → ℚ,
      (∑ B ∈ normShellBox N, F (-B)) = ∑ B ∈ normShellBox N, F B := by
    intro F
    refine Finset.sum_bij'
      (fun B _hB => -B)
      (fun B _hB => -B)
      ?hi ?hj ?left ?right ?h
    · intro B hB
      simp only [normShellBox, Finset.mem_Icc] at hB ⊢
      omega
    · intro B hB
      simp only [normShellBox, Finset.mem_Icc] at hB ⊢
      omega
    · intro B hB
      simp
    · intro B hB
      simp
    · intro B hB
      rfl
  have hdouble : ∀ F : ℤ → ℚ,
      2 * (∑ B ∈ normShellBox N, F B) =
        ∑ B ∈ normShellBox N, (F B + F (-B)) := by
    intro F
    calc
      2 * (∑ B ∈ normShellBox N, F B)
          = (∑ B ∈ normShellBox N, F B) +
              (∑ B ∈ normShellBox N, F B) := by ring
      _ = (∑ B ∈ normShellBox N, F B) +
              (∑ B ∈ normShellBox N, F (-B)) := by
              rw [hneg_sum F]
      _ = ∑ B ∈ normShellBox N, (F B + F (-B)) := by
              rw [Finset.sum_add_distrib]
  have hpair_sum :
      (∑ B ∈ normShellBox N, (FK B + FK (-B))) =
        ∑ B ∈ normShellBox N, (FH B + FH (-B)) := by
    apply Finset.sum_congr rfl
    intro B hB
    by_cases hnorm : A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1
    · have hnorm_neg : A ^ 2 + (-B) ^ 2 = 4 * (N : ℤ) + 1 := by
        rw [show (-B) ^ 2 = B ^ 2 by ring]
        exact hnorm
      have hodd : (A ^ 2 + B ^ 2) % 2 = 1 := by
        rw [hnorm]
        omega
      have h5 : (A ^ 2 + B ^ 2) % 5 ≠ 0 := by
        rw [hnorm]
        exact h5N
      have hpairZ := gaussK_pair_eq_gaussH_pair_sum_t0 (a := A) (b := B) hodd h5
      calc
        FK B + FK (-B)
            = (((gaussK (A,B) + gaussK (A,-B) : ℤ) : ℚ)) := by
                simp [FK, hnorm]
        _ = (((gaussH (A,B) + gaussH (A,-B) : ℤ) : ℚ)) := by
                exact_mod_cast hpairZ
        _ = FH B + FH (-B) := by
                simp [FH, hnorm]
    · have hnorm_neg : A ^ 2 + (-B) ^ 2 ≠ 4 * (N : ℤ) + 1 := by
        intro h
        apply hnorm
        rw [← h]
        ring
      simp [FK, FH, hnorm]
  have htwice :
      2 * (∑ B ∈ normShellBox N, FK B) =
        2 * (∑ B ∈ normShellBox N, FH B) := by
    calc
      2 * (∑ B ∈ normShellBox N, FK B)
          = ∑ B ∈ normShellBox N, (FK B + FK (-B)) := hdouble FK
      _ = ∑ B ∈ normShellBox N, (FH B + FH (-B)) := hpair_sum
      _ = 2 * (∑ B ∈ normShellBox N, FH B) := (hdouble FH).symm
  have hmain : (∑ B ∈ normShellBox N, FK B) =
      ∑ B ∈ normShellBox N, FH B :=
    mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) htwice
  simpa [FK, FH] using hmain

theorem fullNormShellKSum_eq_fullNormShellHSum_of_t0 (N : ℕ)
    (h5N : (4 * (N : ℤ) + 1) % 5 ≠ 0) :
    fullNormShellKSum N =
      ∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ) := by
  unfold fullNormShellKSum fullNormShell
  rw [Finset.sum_filter, Finset.sum_filter]
  have hKprod :
      (∑ z ∈ (normShellBox N).product (normShellBox N),
        if z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 then
          ((gaussK z : ℤ) : ℚ)
        else 0) =
        ∑ A ∈ normShellBox N, ∑ B ∈ normShellBox N,
          if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
            ((gaussK (A,B) : ℤ) : ℚ)
          else 0 := by
    exact Finset.sum_product (normShellBox N) (normShellBox N)
      (fun z : ℤ × ℤ =>
        if z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 then
          ((gaussK z : ℤ) : ℚ)
        else 0)
  have hHprod :
      (∑ z ∈ (normShellBox N).product (normShellBox N),
        if z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 then
          ((gaussH z : ℤ) : ℚ)
        else 0) =
        ∑ A ∈ normShellBox N, ∑ B ∈ normShellBox N,
          if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
            ((gaussH (A,B) : ℤ) : ℚ)
          else 0 := by
    exact Finset.sum_product (normShellBox N) (normShellBox N)
      (fun z : ℤ × ℤ =>
        if z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 then
          ((gaussH z : ℤ) : ℚ)
        else 0)
  rw [hKprod, hHprod]
  apply Finset.sum_congr rfl
  intro A hA
  exact normShellBox_sum_gaussK_eq_gaussH_of_t0 N A h5N



theorem pentagonalSectorInverse_mem_pentagonalShellPairs {N : ℕ} {z : GaussianInt}
    (hz : z ∈ pentagonalSector N) :
    pentagonalSectorInverse z ∈ pentagonalShellPairs N := by
  let kl := pentagonalSectorInverse z
  have hto : pentagonalToGauss kl.1 kl.2 = z := by
    simpa [kl] using pentagonalToGauss_pentagonalSectorInverse hz
  rw [pentagonalSector, Finset.mem_filter] at hz
  rcases hz with ⟨hfull, _hsec⟩
  rw [fullNormShell, Finset.mem_filter] at hfull
  have hnorm_z : z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 := hfull.2
  have hnorm_kl : gaussNormSq (pentagonalToGauss kl.1 kl.2) = 4 * (N : ℤ) + 1 := by
    rw [hto]
    exact hnorm_z
  have hsum_int : ((pentagonal014Exp kl.1 + pentagonal023Exp kl.2 : ℕ) : ℤ) = N := by
    rw [pentagonalToGauss_norm] at hnorm_kl
    norm_num [Nat.cast_add] at hnorm_kl
    omega
  have hsum_nat : pentagonal014Exp kl.1 + pentagonal023Exp kl.2 = N := by
    exact_mod_cast hsum_int
  have hk_mem_small :
      kl.1 ∈ Finset.Icc (-(pentagonal014Exp kl.1 + 1 : ℤ))
        (pentagonal014Exp kl.1 + 1 : ℤ) :=
    pentagonal014Exp_mem_Icc_of_eq (k := kl.1) rfl
  have hl_mem_small :
      kl.2 ∈ Finset.Icc (-(pentagonal023Exp kl.2 + 1 : ℤ))
        (pentagonal023Exp kl.2 + 1 : ℤ) :=
    pentagonal023Exp_mem_Icc_of_eq (k := kl.2) rfl
  have hk_mem : kl.1 ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) := by
    have hle : pentagonal014Exp kl.1 ≤ N := by omega
    simp only [Finset.mem_Icc] at hk_mem_small ⊢
    constructor <;> omega
  have hl_mem : kl.2 ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) := by
    have hle : pentagonal023Exp kl.2 ≤ N := by omega
    simp only [Finset.mem_Icc] at hl_mem_small ⊢
    constructor <;> omega
  rw [pentagonalShellPairs, Finset.mem_filter]
  constructor
  · exact Finset.mem_product.mpr ⟨hk_mem, hl_mem⟩
  · exact hsum_nat

theorem fullShellInversePair_mem {N : ℕ} {z : GaussianInt}
    (hz : z ∈ fullNormShell N) :
    fullShellInversePair z ∈ jacobiShellPairs N := by
  rcases z with ⟨A, B⟩
  rw [fullNormShell, Finset.mem_filter] at hz
  rcases hz with ⟨_hbox, hnorm⟩
  have hRodd : (A - B) % 2 = 1 := (rs_odd_of_norm_shell hnorm).1
  have hSodd : (A + B) % 2 = 1 := (rs_odd_of_norm_shell hnorm).2
  let r := oddAbsIndex (A + B)
  let s := oddAbsIndex (A - B)
  have hRtri := oddAbsIndex_square_formula hRodd
  have hStri := oddAbsIndex_square_formula hSodd
  have hRS : (A - B) ^ 2 + (A + B) ^ 2 = 8 * (N : ℤ) + 2 := by
    calc
      (A - B) ^ 2 + (A + B) ^ 2 = 2 * (A ^ 2 + B ^ 2) := by ring
      _ = 8 * (N : ℤ) + 2 := by rw [hnorm]; ring
  have htri_int : ((triangularIndex r + triangularIndex s : ℕ) : ℤ) = N := by
    have hsum : 8 * ((triangularIndex r : ℤ) + (triangularIndex s : ℤ)) + 2 =
        8 * (N : ℤ) + 2 := by
      calc
        8 * ((triangularIndex r : ℤ) + (triangularIndex s : ℤ)) + 2
            = (8 * (triangularIndex r : ℤ) + 1) +
                (8 * (triangularIndex s : ℤ) + 1) := by ring
        _ = (A + B) ^ 2 + (A - B) ^ 2 := by
              rw [show 8 * (triangularIndex r : ℤ) + 1 = (A + B) ^ 2 by
                simpa [r] using hStri]
              rw [show 8 * (triangularIndex s : ℤ) + 1 = (A - B) ^ 2 by
                simpa [s] using hRtri]
        _ = 8 * (N : ℤ) + 2 := by
              rw [← hRS]
              ring
    norm_num [Nat.cast_add]
    omega
  have htri_nat : triangularIndex r + triangularIndex s = N := by
    exact_mod_cast htri_int
  have hrle : r < N + 1 := by
    have hr_tri_le : triangularIndex r ≤ N := by omega
    have hr_self_le : r ≤ triangularIndex r := by
      simpa [triangularIndex] using k_le_triangular r
    omega
  have hsle : s < N + 1 := by
    have hs_tri_le : triangularIndex s ≤ N := by omega
    have hs_self_le : s ≤ triangularIndex s := by
      simpa [triangularIndex] using k_le_triangular s
    omega
  simp [fullShellInversePair, jacobiShellPairs, r, s, hrle, hsle, htri_nat]

theorem fullShellInverse_mem_jacobiOrbitDomain {N : ℕ} {z : GaussianInt}
    (hz : z ∈ fullNormShell N) :
    fullShellInverse z ∈ jacobiOrbitDomain N := by
  simp [fullShellInverse, jacobiOrbitDomain, fullShellInversePair_mem hz]

theorem fullShellInverse_jacobiOrbitPoint
    (x : Fin 4 × (ℕ × ℕ)) :
    fullShellInverse (jacobiOrbitPoint x.1 x.2) = x := by
  rcases x with ⟨i, rs⟩
  rcases rs with ⟨r, s⟩
  fin_cases i
  · have hR : 0 < (jacobiToGauss r s).1 - (jacobiToGauss r s).2 := by
      rw [jacobiToGauss_R_eq]
      omega
    have hRlt : (jacobiToGauss r s).2 < (jacobiToGauss r s).1 := by omega
    have hS : 0 < (jacobiToGauss r s).1 + (jacobiToGauss r s).2 := by
      rw [jacobiToGauss_S_eq]
      omega
    have hsign : fullShellInverseSign (jacobiToGauss r s) = ⟨0, by norm_num⟩ := by
      simp [fullShellInverseSign, hRlt, hS]
    have hpair : fullShellInversePair (jacobiToGauss r s) = (r, s) := by
      ext <;> simp [fullShellInversePair, jacobiToGauss_R_eq,
        jacobiToGauss_S_eq, oddAbsIndex_of_pos_odd]
    simp [fullShellInverse, jacobiOrbitPoint, hsign, hpair]
  · have hR : ¬ 0 < (jacobiToGauss r s).2 - (jacobiToGauss r s).1 := by
      rw [show (jacobiToGauss r s).2 - (jacobiToGauss r s).1 =
          -((jacobiToGauss r s).1 - (jacobiToGauss r s).2) by ring]
      rw [jacobiToGauss_R_eq]
      omega
    have hRle : (jacobiToGauss r s).2 ≤ (jacobiToGauss r s).1 := by
      rw [show (jacobiToGauss r s).2 ≤ (jacobiToGauss r s).1 ↔
          0 ≤ (jacobiToGauss r s).1 - (jacobiToGauss r s).2 by omega]
      rw [jacobiToGauss_R_eq]
      omega
    have hS : 0 < (jacobiToGauss r s).2 + (jacobiToGauss r s).1 := by
      rw [show (jacobiToGauss r s).2 + (jacobiToGauss r s).1 =
          (jacobiToGauss r s).1 + (jacobiToGauss r s).2 by ring]
      rw [jacobiToGauss_S_eq]
      omega
    have hsign :
        fullShellInverseSign ((jacobiToGauss r s).2, (jacobiToGauss r s).1) =
          ⟨1, by norm_num⟩ := by
      simp [fullShellInverseSign, hRle, hS]
    have hpair :
        fullShellInversePair ((jacobiToGauss r s).2, (jacobiToGauss r s).1) =
          (r, s) := by
      ext
      · simp [fullShellInversePair]
        rw [show (jacobiToGauss r s).2 + (jacobiToGauss r s).1 =
            (jacobiToGauss r s).1 + (jacobiToGauss r s).2 by ring]
        rw [jacobiToGauss_S_eq, oddAbsIndex_of_pos_odd]
      · simp [fullShellInversePair]
        rw [show (jacobiToGauss r s).2 - (jacobiToGauss r s).1 =
            -((jacobiToGauss r s).1 - (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_R_eq, oddAbsIndex_of_neg_odd]
    simp [fullShellInverse, jacobiOrbitPoint, hsign, hpair]
  · have hR : 0 < -(jacobiToGauss r s).2 - -(jacobiToGauss r s).1 := by
      rw [show -(jacobiToGauss r s).2 - -(jacobiToGauss r s).1 =
          (jacobiToGauss r s).1 - (jacobiToGauss r s).2 by ring]
      rw [jacobiToGauss_R_eq]
      omega
    have hRlt : (jacobiToGauss r s).2 < (jacobiToGauss r s).1 := by
      rw [show (jacobiToGauss r s).2 < (jacobiToGauss r s).1 ↔
          0 < (jacobiToGauss r s).1 - (jacobiToGauss r s).2 by omega]
      rw [jacobiToGauss_R_eq]
      omega
    have hS : ¬ 0 < -(jacobiToGauss r s).2 + -(jacobiToGauss r s).1 := by
      rw [show -(jacobiToGauss r s).2 + -(jacobiToGauss r s).1 =
          -((jacobiToGauss r s).1 + (jacobiToGauss r s).2) by ring]
      rw [jacobiToGauss_S_eq]
      omega
    have hsign :
        fullShellInverseSign (-(jacobiToGauss r s).2, -(jacobiToGauss r s).1) =
          ⟨2, by norm_num⟩ := by
      simp [fullShellInverseSign, hRlt, hS]
    have hpair :
        fullShellInversePair (-(jacobiToGauss r s).2, -(jacobiToGauss r s).1) =
          (r, s) := by
      ext
      · simp [fullShellInversePair]
        rw [show -(jacobiToGauss r s).2 + -(jacobiToGauss r s).1 =
            -((jacobiToGauss r s).1 + (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_S_eq, oddAbsIndex_of_neg_odd]
      · simp [fullShellInversePair]
        rw [show -(jacobiToGauss r s).2 + (jacobiToGauss r s).1 =
            (jacobiToGauss r s).1 - (jacobiToGauss r s).2 by ring]
        rw [jacobiToGauss_R_eq, oddAbsIndex_of_pos_odd]
    simp [fullShellInverse, jacobiOrbitPoint, hsign, hpair]
  · have hR : ¬ 0 < -(jacobiToGauss r s).1 - -(jacobiToGauss r s).2 := by
      rw [show -(jacobiToGauss r s).1 - -(jacobiToGauss r s).2 =
          -((jacobiToGauss r s).1 - (jacobiToGauss r s).2) by ring]
      rw [jacobiToGauss_R_eq]
      omega
    have hRle : (jacobiToGauss r s).2 ≤ (jacobiToGauss r s).1 := by
      rw [show (jacobiToGauss r s).2 ≤ (jacobiToGauss r s).1 ↔
          0 ≤ (jacobiToGauss r s).1 - (jacobiToGauss r s).2 by omega]
      rw [jacobiToGauss_R_eq]
      omega
    have hS : ¬ 0 < -(jacobiToGauss r s).1 + -(jacobiToGauss r s).2 := by
      rw [show -(jacobiToGauss r s).1 + -(jacobiToGauss r s).2 =
          -((jacobiToGauss r s).1 + (jacobiToGauss r s).2) by ring]
      rw [jacobiToGauss_S_eq]
      omega
    have hsign :
        fullShellInverseSign (-(jacobiToGauss r s).1, -(jacobiToGauss r s).2) =
          ⟨3, by norm_num⟩ := by
      simp [fullShellInverseSign, hRle, hS]
    have hpair :
        fullShellInversePair (-(jacobiToGauss r s).1, -(jacobiToGauss r s).2) =
          (r, s) := by
      ext
      · simp [fullShellInversePair]
        rw [show -(jacobiToGauss r s).1 + -(jacobiToGauss r s).2 =
            -((jacobiToGauss r s).1 + (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_S_eq, oddAbsIndex_of_neg_odd]
      · simp [fullShellInversePair]
        rw [show -(jacobiToGauss r s).1 + (jacobiToGauss r s).2 =
            -((jacobiToGauss r s).1 - (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_R_eq, oddAbsIndex_of_neg_odd]
    simp [fullShellInverse, jacobiOrbitPoint, hsign, hpair]

theorem gaussian_eq_of_sub_add_eq {z w : GaussianInt}
    (hR : z.1 - z.2 = w.1 - w.2)
    (hS : z.1 + z.2 = w.1 + w.2) :
    z = w := by
  rcases z with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  ext <;> omega

theorem int_natAbs_eq_of_pos {x : ℤ} (hx : 0 < x) :
    (x.natAbs : ℤ) = x := by
  exact Int.natAbs_of_nonneg (by omega)

theorem int_natAbs_eq_neg_of_not_pos_odd {x : ℤ}
    (hodd : x % 2 = 1) (hx : ¬ 0 < x) :
    (x.natAbs : ℤ) = -x := by
  have hx0 : x ≠ 0 := by
    intro hzero
    rw [hzero] at hodd
    norm_num at hodd
  have hxneg : x < 0 := by omega
  have h := Int.natAbs_of_nonneg (a := -x) (by omega : 0 ≤ -x)
  rwa [Int.natAbs_neg] at h

theorem jacobiOrbitPoint_fullShellInverse {N : ℕ} {z : GaussianInt}
    (hz : z ∈ fullNormShell N) :
    jacobiOrbitPoint (fullShellInverse z).1 (fullShellInverse z).2 = z := by
  rcases z with ⟨A, B⟩
  rw [fullNormShell, Finset.mem_filter] at hz
  rcases hz with ⟨_hbox, hnorm⟩
  let R : ℤ := A - B
  let S : ℤ := A + B
  let r : ℕ := oddAbsIndex S
  let s : ℕ := oddAbsIndex R
  have hRodd : R % 2 = 1 := by
    simpa [R] using (rs_odd_of_norm_shell hnorm).1
  have hSodd : S % 2 = 1 := by
    simpa [S] using (rs_odd_of_norm_shell hnorm).2
  have hRidx : 2 * (s : ℤ) + 1 = (R.natAbs : ℤ) := by
    simpa [s] using two_mul_oddAbsIndex_add_one hRodd
  have hSidx : 2 * (r : ℤ) + 1 = (S.natAbs : ℤ) := by
    simpa [r] using two_mul_oddAbsIndex_add_one hSodd
  have hpair : fullShellInversePair (A, B) = (r, s) := rfl
  by_cases hRpos : 0 < R
  · by_cases hSpos : 0 < S
    · have hRabs : (R.natAbs : ℤ) = R := int_natAbs_eq_of_pos hRpos
      have hSabs : (S.natAbs : ℤ) = S := int_natAbs_eq_of_pos hSpos
      have hRlt : B < A := by
        dsimp [R] at hRpos
        omega
      have hsign : fullShellInverseSign (A, B) = ⟨0, by norm_num⟩ := by
        simp [fullShellInverseSign, S, hRlt, hSpos]
      rw [fullShellInverse, hsign, hpair]
      change jacobiToGauss r s = (A, B)
      apply gaussian_eq_of_sub_add_eq
      · rw [jacobiToGauss_R_eq, hRidx, hRabs]
      · rw [jacobiToGauss_S_eq, hSidx, hSabs]
    · have hRabs : (R.natAbs : ℤ) = R := int_natAbs_eq_of_pos hRpos
      have hSabs : (S.natAbs : ℤ) = -S :=
        int_natAbs_eq_neg_of_not_pos_odd hSodd hSpos
      have hRlt : B < A := by
        dsimp [R] at hRpos
        omega
      have hsign : fullShellInverseSign (A, B) = ⟨2, by norm_num⟩ := by
        simp [fullShellInverseSign, S, hRlt, hSpos]
      rw [fullShellInverse, hsign, hpair]
      change (-(jacobiToGauss r s).2, -(jacobiToGauss r s).1) = (A, B)
      apply gaussian_eq_of_sub_add_eq
      · rw [show -(jacobiToGauss r s).2 - -(jacobiToGauss r s).1 =
            (jacobiToGauss r s).1 - (jacobiToGauss r s).2 by ring]
        rw [jacobiToGauss_R_eq, hRidx, hRabs]
      · rw [show -(jacobiToGauss r s).2 + -(jacobiToGauss r s).1 =
            -((jacobiToGauss r s).1 + (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_S_eq, hSidx, hSabs]
        ring
  · by_cases hSpos : 0 < S
    · have hRabs : (R.natAbs : ℤ) = -R :=
        int_natAbs_eq_neg_of_not_pos_odd hRodd hRpos
      have hSabs : (S.natAbs : ℤ) = S := int_natAbs_eq_of_pos hSpos
      have hRle : A ≤ B := by
        dsimp [R] at hRpos
        omega
      have hsign : fullShellInverseSign (A, B) = ⟨1, by norm_num⟩ := by
        simp [fullShellInverseSign, S, hRle, hSpos]
      rw [fullShellInverse, hsign, hpair]
      change ((jacobiToGauss r s).2, (jacobiToGauss r s).1) = (A, B)
      apply gaussian_eq_of_sub_add_eq
      · rw [show (jacobiToGauss r s).2 - (jacobiToGauss r s).1 =
            -((jacobiToGauss r s).1 - (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_R_eq, hRidx, hRabs]
        ring
      · rw [show (jacobiToGauss r s).2 + (jacobiToGauss r s).1 =
            (jacobiToGauss r s).1 + (jacobiToGauss r s).2 by ring]
        rw [jacobiToGauss_S_eq, hSidx, hSabs]
    · have hRabs : (R.natAbs : ℤ) = -R :=
        int_natAbs_eq_neg_of_not_pos_odd hRodd hRpos
      have hSabs : (S.natAbs : ℤ) = -S :=
        int_natAbs_eq_neg_of_not_pos_odd hSodd hSpos
      have hRle : A ≤ B := by
        dsimp [R] at hRpos
        omega
      have hsign : fullShellInverseSign (A, B) = ⟨3, by norm_num⟩ := by
        simp [fullShellInverseSign, S, hRle, hSpos]
      rw [fullShellInverse, hsign, hpair]
      change (-(jacobiToGauss r s).1, -(jacobiToGauss r s).2) = (A, B)
      apply gaussian_eq_of_sub_add_eq
      · rw [show -(jacobiToGauss r s).1 - -(jacobiToGauss r s).2 =
            -((jacobiToGauss r s).1 - (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_R_eq, hRidx, hRabs]
        ring
      · rw [show -(jacobiToGauss r s).1 + -(jacobiToGauss r s).2 =
            -((jacobiToGauss r s).1 + (jacobiToGauss r s).2) by ring]
        rw [jacobiToGauss_S_eq, hSidx, hSabs]
        ring

theorem jacobiOrbitDomain_sum_eq_fullNormShell_sum (N : ℕ) :
    (∑ x ∈ jacobiOrbitDomain N,
        ((gaussH (jacobiOrbitPoint x.1 x.2) : ℤ) : ℚ)) =
      ∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ) := by
  refine Finset.sum_bij'
    (fun x hx => jacobiOrbitPoint x.1 x.2)
    (fun z hz => fullShellInverse z)
    ?hi ?hj ?left ?right ?h
  · intro x hx
    exact jacobiOrbitPoint_mem_fullNormShell N x hx
  · intro z hz
    exact fullShellInverse_mem_jacobiOrbitDomain hz
  · intro x hx
    exact fullShellInverse_jacobiOrbitPoint x
  · intro z hz
    exact jacobiOrbitPoint_fullShellInverse hz
  · intro x hx
    rfl

theorem jacobiOrbitDomain_sum_eq_four_jacobiShellPairs_sum (N : ℕ) :
    (∑ x ∈ jacobiOrbitDomain N,
        ((gaussH (jacobiOrbitPoint x.1 x.2) : ℤ) : ℚ)) =
      4 * ∑ rs ∈ jacobiShellPairs N,
        ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
  calc
    (∑ x ∈ jacobiOrbitDomain N,
        ((gaussH (jacobiOrbitPoint x.1 x.2) : ℤ) : ℚ))
        = ∑ i : Fin 4, ∑ rs ∈ jacobiShellPairs N,
            ((gaussH (jacobiOrbitPoint i rs) : ℤ) : ℚ) := by
            simp [jacobiOrbitDomain, Finset.sum_product]
    _ = ∑ rs ∈ jacobiShellPairs N, ∑ i : Fin 4,
            ((gaussH (jacobiOrbitPoint i rs) : ℤ) : ℚ) := by
            rw [Finset.sum_comm]
    _ = ∑ rs ∈ jacobiShellPairs N,
            4 * ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
            apply Finset.sum_congr rfl
            intro rs hrs
            calc
              (∑ i : Fin 4, ((gaussH (jacobiOrbitPoint i rs) : ℤ) : ℚ))
                  = ∑ i : Fin 4,
                      ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
                    apply Finset.sum_congr rfl
                    intro i _hi
                    rw [jacobiOrbitPoint_gaussH]
              _ = 4 * ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
                    rw [Fin.sum_univ_four]
                    ring
    _ = 4 * ∑ rs ∈ jacobiShellPairs N,
            ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
            rw [Finset.mul_sum]

theorem fullNormShell_sum_eq_four_jacobiShellPairs_sum (N : ℕ) :
    (∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ)) =
      4 * ∑ rs ∈ jacobiShellPairs N,
        ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
  rw [← jacobiOrbitDomain_sum_eq_fullNormShell_sum N]
  exact jacobiOrbitDomain_sum_eq_four_jacobiShellPairs_sum N

theorem jacobiThetaSquareCoeffExpanded_eq_jacobiShellPairs_sum (N : ℕ) :
    jacobiThetaSquareCoeffExpanded N =
      ∑ rs ∈ jacobiShellPairs N,
        ((gaussH (jacobiToGauss rs.1 rs.2) : ℤ) : ℚ) := by
  unfold jacobiThetaSquareCoeffExpanded jacobiShellPairs
  rw [Finset.sum_filter]
  have hleft :
      (∑ r ∈ Finset.range (N + 1),
        ∑ s ∈ Finset.range (N + 1),
          if triangularIndex r + triangularIndex s = N then
            jacobiSignAt r * jacobiSignAt s
          else 0) =
        ∑ rs ∈ (Finset.range (N + 1)).product (Finset.range (N + 1)),
          if triangularIndex rs.1 + triangularIndex rs.2 = N then
            jacobiSignAt rs.1 * jacobiSignAt rs.2
          else 0 := by
    exact (Finset.sum_product (Finset.range (N + 1)) (Finset.range (N + 1))
      (fun rs : ℕ × ℕ =>
        if triangularIndex rs.1 + triangularIndex rs.2 = N then
          jacobiSignAt rs.1 * jacobiSignAt rs.2
        else 0)).symm
  rw [hleft]
  apply Finset.sum_congr rfl
  intro rs _hrs
  rcases rs with ⟨r, s⟩
  by_cases h : triangularIndex r + triangularIndex s = N
  · simp [h, jacobiExpandedWeight_eq_gaussH]
  · simp [h]

theorem fullNormShellHQuarterSum_eq_fullNormShell_sum_div (N : ℕ) :
    fullNormShellHQuarterSum N =
      (∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ)) / 4 := by
  have hsum :
      (∑ A ∈ normShellBox N,
        ∑ B ∈ normShellBox N,
          if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
            ((gaussH (A,B) : ℤ) : ℚ)
          else 0) =
        ∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ) := by
    unfold fullNormShell
    rw [Finset.sum_filter]
    have hleft :
        (∑ A ∈ normShellBox N,
          ∑ B ∈ normShellBox N,
            if A ^ 2 + B ^ 2 = 4 * (N : ℤ) + 1 then
              ((gaussH (A,B) : ℤ) : ℚ)
            else 0) =
          ∑ z ∈ (normShellBox N).product (normShellBox N),
            if z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 then
              ((gaussH z : ℤ) : ℚ)
            else 0 := by
      exact (Finset.sum_product (normShellBox N) (normShellBox N)
        (fun z : ℤ × ℤ =>
          if z.1 ^ 2 + z.2 ^ 2 = 4 * (N : ℤ) + 1 then
            ((gaussH z : ℤ) : ℚ)
          else 0)).symm
    rw [hleft]
  unfold fullNormShellHQuarterSum
  rw [hsum]

theorem jacobiThetaSquareCoeffExpanded_eq_fullNormShellHQuarterSum (N : ℕ) :
    jacobiThetaSquareCoeffExpanded N = fullNormShellHQuarterSum N := by
  rw [jacobiThetaSquareCoeffExpanded_eq_jacobiShellPairs_sum,
    fullNormShellHQuarterSum_eq_fullNormShell_sum_div,
    fullNormShell_sum_eq_four_jacobiShellPairs_sum]
  ring

theorem jacobiThetaSquareCoeff_eq_fullNormShellHQuarterSum (N : ℕ) :
    jacobiThetaSquareCoeff N = fullNormShellHQuarterSum N := by
  rw [jacobiThetaSquareCoeff_eq_expanded,
    jacobiThetaSquareCoeffExpanded_eq_fullNormShellHQuarterSum]

theorem pentagonalWronskianCoeffExpanded_eq_pentagonalShellPairs_sum_gaussK (N : ℕ) :
    pentagonalWronskianCoeffExpanded N =
      ∑ kl ∈ pentagonalShellPairs N,
        ((gaussK (pentagonalToGauss kl.1 kl.2) : ℤ) : ℚ) := by
  unfold pentagonalWronskianCoeffExpanded pentagonalShellPairs
  rw [Finset.sum_filter]
  have hleft :
      (∑ k ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
        ∑ l ∈ Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ),
          if pentagonal014Exp k + pentagonal023Exp l = N then
            pentagonalCoeffPairWeight k l
          else 0) =
        ∑ kl ∈
          (Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)).product
            (Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)),
          if pentagonal014Exp kl.1 + pentagonal023Exp kl.2 = N then
            pentagonalCoeffPairWeight kl.1 kl.2
          else 0 := by
    exact (Finset.sum_product
      (Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ))
      (Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ))
      (fun kl : ℤ × ℤ =>
        if pentagonal014Exp kl.1 + pentagonal023Exp kl.2 = N then
          pentagonalCoeffPairWeight kl.1 kl.2
        else 0)).symm
  rw [hleft]
  apply Finset.sum_congr rfl
  intro kl _hkl
  rcases kl with ⟨k, l⟩
  by_cases h : pentagonal014Exp k + pentagonal023Exp l = N
  · simp [h, pentagonalCoeffPairWeight_eq_gaussK]
  · simp [h]

theorem pentagonalShellPairs_sum_gaussK_eq_pentagonalSector_sum_gaussK (N : ℕ) :
    (∑ kl ∈ pentagonalShellPairs N,
        ((gaussK (pentagonalToGauss kl.1 kl.2) : ℤ) : ℚ)) =
      ∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ) := by
  refine Finset.sum_bij'
    (fun kl hkl => pentagonalToGauss kl.1 kl.2)
    (fun z hz => pentagonalSectorInverse z)
    ?hi ?hj ?left ?right ?h
  · intro kl hkl
    exact pentagonalToGauss_mem_pentagonalSector hkl
  · intro z hz
    exact pentagonalSectorInverse_mem_pentagonalShellPairs hz
  · intro kl hkl
    rcases kl with ⟨k, l⟩
    exact pentagonalSectorInverse_pentagonalToGauss k l
  · intro z hz
    exact pentagonalToGauss_pentagonalSectorInverse hz
  · intro kl hkl
    rfl

theorem pentagonalWronskianCoeffExpanded_eq_pentagonalSector_sum_gaussK (N : ℕ) :
    pentagonalWronskianCoeffExpanded N =
      ∑ z ∈ pentagonalSector N, ((gaussK z : ℤ) : ℚ) := by
  rw [pentagonalWronskianCoeffExpanded_eq_pentagonalShellPairs_sum_gaussK,
    pentagonalShellPairs_sum_gaussK_eq_pentagonalSector_sum_gaussK]

theorem pentagonalWronskianCoeffExpanded_eq_fullNormShellKSum_div (N : ℕ) :
    pentagonalWronskianCoeffExpanded N = fullNormShellKSum N / 4 := by
  rw [pentagonalWronskianCoeffExpanded_eq_pentagonalSector_sum_gaussK,
    pentagonalSector_sum_gaussK_eq_fullNormShellKSum_div]







set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem pentagonalWronskianCoeff_eq_expanded (N : ℕ) :
    pentagonalWronskianCoeff N = pentagonalWronskianCoeffExpanded N := by
  let B : Finset ℤ := Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ)
  have hbase : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      pentagonal014Coeff ℚ ij.1 * pentagonal023Coeff ℚ ij.2) =
      ∑ k ∈ B, ∑ l ∈ B,
        if pentagonal014Exp k + pentagonal023Exp l = N then
          negOnePowInt ℚ k * negOnePowInt ℚ l else 0 := by
    calc
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        pentagonal014Coeff ℚ ij.1 * pentagonal023Coeff ℚ ij.2)
          = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
              (∑ k ∈ B, if pentagonal014Exp k = ij.1 then negOnePowInt ℚ k else 0) *
                (∑ l ∈ B, if pentagonal023Exp l = ij.2 then negOnePowInt ℚ l else 0) := by
              apply Finset.sum_congr rfl
              intro ij hij
              have hsum : ij.1 + ij.2 = N := by
                simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hij
              have hle1 : ij.1 ≤ N := by omega
              have hle2 : ij.2 ≤ N := by omega
              rw [pentagonal014Coeff_eq_sum_Icc_of_le (n := ij.1) (N := N) hle1]
              rw [pentagonal023Coeff_eq_sum_Icc_of_le (n := ij.2) (N := N) hle2]
          _ = ∑ k ∈ B, ∑ l ∈ B,
            if pentagonal014Exp k + pentagonal023Exp l = N then
              negOnePowInt ℚ k * negOnePowInt ℚ l else 0 := by
              exact antidiagonal_indicator_product N B B pentagonal014Exp pentagonal023Exp
                (fun k => negOnePowInt ℚ k) (fun l => negOnePowInt ℚ l)
  have hder1 : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      pentagonal023Coeff ℚ ij.1 * pentagonal014Coeff ℚ ij.2 * (ij.2 : ℚ)) =
      ∑ l ∈ B, ∑ k ∈ B,
        if pentagonal023Exp l + pentagonal014Exp k = N then
          negOnePowInt ℚ l * negOnePowInt ℚ k * (pentagonal014Exp k : ℚ) else 0 := by
    calc
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        pentagonal023Coeff ℚ ij.1 * pentagonal014Coeff ℚ ij.2 * (ij.2 : ℚ))
          = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
              (∑ l ∈ B, if pentagonal023Exp l = ij.1 then negOnePowInt ℚ l else 0) *
                (∑ k ∈ B, if pentagonal014Exp k = ij.2 then negOnePowInt ℚ k else 0) *
                (ij.2 : ℚ) := by
              apply Finset.sum_congr rfl
              intro ij hij
              have hsum : ij.1 + ij.2 = N := by
                simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hij
              have hle1 : ij.1 ≤ N := by omega
              have hle2 : ij.2 ≤ N := by omega
              rw [pentagonal023Coeff_eq_sum_Icc_of_le (n := ij.1) (N := N) hle1]
              rw [pentagonal014Coeff_eq_sum_Icc_of_le (n := ij.2) (N := N) hle2]
          _ = ∑ l ∈ B, ∑ k ∈ B,
            if pentagonal023Exp l + pentagonal014Exp k = N then
              negOnePowInt ℚ l * negOnePowInt ℚ k * (pentagonal014Exp k : ℚ) else 0 := by
              exact antidiagonal_indicator_product_rightWeight N B B pentagonal023Exp pentagonal014Exp
                (fun l => negOnePowInt ℚ l) (fun k => negOnePowInt ℚ k)
  have hder2 : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
      pentagonal014Coeff ℚ ij.1 * pentagonal023Coeff ℚ ij.2 * (ij.2 : ℚ)) =
      ∑ k ∈ B, ∑ l ∈ B,
        if pentagonal014Exp k + pentagonal023Exp l = N then
          negOnePowInt ℚ k * negOnePowInt ℚ l * (pentagonal023Exp l : ℚ) else 0 := by
    calc
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
        pentagonal014Coeff ℚ ij.1 * pentagonal023Coeff ℚ ij.2 * (ij.2 : ℚ))
          = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal N,
              (∑ k ∈ B, if pentagonal014Exp k = ij.1 then negOnePowInt ℚ k else 0) *
                (∑ l ∈ B, if pentagonal023Exp l = ij.2 then negOnePowInt ℚ l else 0) *
                (ij.2 : ℚ) := by
              apply Finset.sum_congr rfl
              intro ij hij
              have hsum : ij.1 + ij.2 = N := by
                simpa [Finset.HasAntidiagonal.mem_antidiagonal] using hij
              have hle1 : ij.1 ≤ N := by omega
              have hle2 : ij.2 ≤ N := by omega
              rw [pentagonal014Coeff_eq_sum_Icc_of_le (n := ij.1) (N := N) hle1]
              rw [pentagonal023Coeff_eq_sum_Icc_of_le (n := ij.2) (N := N) hle2]
          _ = ∑ k ∈ B, ∑ l ∈ B,
            if pentagonal014Exp k + pentagonal023Exp l = N then
              negOnePowInt ℚ k * negOnePowInt ℚ l * (pentagonal023Exp l : ℚ) else 0 := by
              exact antidiagonal_indicator_product_rightWeight N B B pentagonal014Exp pentagonal023Exp
                (fun k => negOnePowInt ℚ k) (fun l => negOnePowInt ℚ l)
  unfold pentagonalWronskianCoeff pentagonalWronskianCoeffExpanded pentagonalCoeffPairWeight
  rw [hbase, hder1, hder2]
  have hder1_reindexed :
      (∑ l ∈ B, ∑ k ∈ B,
        if pentagonal023Exp l + pentagonal014Exp k = N then
          negOnePowInt ℚ l * negOnePowInt ℚ k * (pentagonal014Exp k : ℚ) else 0) =
      ∑ k ∈ B, ∑ l ∈ B,
        if pentagonal014Exp k + pentagonal023Exp l = N then
          negOnePowInt ℚ k * negOnePowInt ℚ l * (pentagonal014Exp k : ℚ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _hk
    apply Finset.sum_congr rfl
    intro l _hl
    by_cases h : pentagonal014Exp k + pentagonal023Exp l = N
    · have h' : pentagonal023Exp l + pentagonal014Exp k = N := by omega
      simp [h, h', mul_comm, mul_assoc]
    · have h' : pentagonal023Exp l + pentagonal014Exp k ≠ N := by omega
      simp [h, h']
  rw [hder1_reindexed]
  simp only [B]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  apply Finset.sum_congr rfl
  intro l _hl
  by_cases h : pentagonal014Exp k + pentagonal023Exp l = N
  · simp [h]
    ring
  · simp [h]





theorem nat_eq_four_mul_sub_one_div_four_add_one_of_int_mod_four_eq_one
    (M : ℕ) (hM4 : ((M : ℤ) % 4) = 1) :
    M = 4 * ((M - 1) / 4) + 1 := by
  have hMmod : M % 4 = 1 := by
    omega
  omega

theorem nat_pos_of_int_mod_four_eq_one
    (M : ℕ) (hM4 : ((M : ℤ) % 4) = 1) :
    0 < M := by
  omega

theorem nat_div_five_mod_four_one_of_mod_four_one
    (M : ℕ) (hM4 : ((M : ℤ) % 4) = 1) (hM5 : M % 5 = 0) :
    (((M / 5 : ℕ) : ℤ) % 4) = 1 := by
  have hdiv : 5 ∣ M := Nat.dvd_of_mod_eq_zero hM5
  have hMmul : 5 * (M / 5) = M := Nat.mul_div_cancel' hdiv
  have hcast : (M : ℤ) = 5 * ((M / 5 : ℕ) : ℤ) := by
    exact_mod_cast hMmul.symm
  omega

theorem nat_div_five_mod_two_one_of_mod_four_one
    (M : ℕ) (hM4 : ((M : ℤ) % 4) = 1) (hM5 : M % 5 = 0) :
    (((M / 5 : ℕ) : ℤ) % 2) = 1 := by
  have hm4 := nat_div_five_mod_four_one_of_mod_four_one M hM4 hM5
  omega

theorem normShellKSumByNorm_eq_normShellHSumByNorm_of_mod_four_one
    (M : ℕ) (hM4 : ((M : ℤ) % 4) = 1) :
    normShellKSumByNorm M = normShellHSumByNorm M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
      by_cases hM5 : M % 5 = 0
      · have hMpos : 0 < M := nat_pos_of_int_mod_four_eq_one M hM4
        let m : ℕ := M / 5
        have hMmul : 5 * m = M := by
          exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hM5)
        have hm4 : ((m : ℤ) % 4) = 1 := by
          dsimp [m]
          exact nat_div_five_mod_four_one_of_mod_four_one M hM4 hM5
        have hmodd : ((m : ℤ) % 2) = 1 := by
          dsimp [m]
          exact nat_div_five_mod_two_one_of_mod_four_one M hM4 hM5
        have hm_lt : m < M := by
          dsimp [m]
          omega
        have ihm : normShellKSumByNorm m = normShellHSumByNorm m :=
          ih m hm_lt hm4
        by_cases hm5 : m % 5 = 0
        · have hmdiv4 : (((m / 5 : ℕ) : ℤ) % 4) = 1 :=
            nat_div_five_mod_four_one_of_mod_four_one m hm4 hm5
          have hmdiv_lt : m / 5 < M := by
            have hm_nonneg : m / 5 ≤ m := Nat.div_le_self m 5
            omega
          have ihmdiv :
              normShellKSumByNorm (m / 5) = normShellHSumByNorm (m / 5) :=
            ih (m / 5) hmdiv_lt hmdiv4
          calc
            normShellKSumByNorm M
                = normShellKSumByNorm (5 * m) := by rw [hMmul]
            _ = -6 * normShellKSumByNorm m -
                  25 * normShellKSumByNorm (m / 5) := by
                  rw [normShellKSumByNorm_five_mul_recurrence_of_five_dvd
                    m hmodd hm5]
            _ = -6 * normShellHSumByNorm m -
                  25 * normShellHSumByNorm (m / 5) := by
                  rw [ihm, ihmdiv]
            _ = normShellHSumByNorm (5 * m) := by
                  rw [normShellHSumByNorm_five_mul_recurrence_of_five_dvd m hm5]
            _ = normShellHSumByNorm M := by rw [hMmul]
        · calc
            normShellKSumByNorm M
                = normShellKSumByNorm (5 * m) := by rw [hMmul]
            _ = -6 * normShellKSumByNorm m := by
                  rw [normShellKSumByNorm_five_mul_recurrence_of_not_five_dvd
                    m hmodd hm5]
            _ = -6 * normShellHSumByNorm m := by rw [ihm]
            _ = normShellHSumByNorm (5 * m) := by
                  rw [normShellHSumByNorm_five_mul_recurrence_of_not_five_dvd m hm5]
            _ = normShellHSumByNorm M := by rw [hMmul]
      · let N : ℕ := (M - 1) / 4
        have hMeq : M = 4 * N + 1 := by
          dsimp [N]
          exact nat_eq_four_mul_sub_one_div_four_add_one_of_int_mod_four_eq_one M hM4
        have h5N : (4 * (N : ℤ) + 1) % 5 ≠ 0 := by
          have hM5Z : ((M : ℤ) % 5) ≠ 0 := by omega
          rw [hMeq] at hM5Z
          exact hM5Z
        calc
          normShellKSumByNorm M
              = normShellKSumByNorm (4 * N + 1) := by rw [hMeq]
          _ = fullNormShellKSum N := normShellKSumByNorm_four_mul_add_one N
          _ = ∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ) :=
                fullNormShellKSum_eq_fullNormShellHSum_of_t0 N h5N
          _ = normShellHSumByNorm (4 * N + 1) :=
                (normShellHSumByNorm_four_mul_add_one N).symm
          _ = normShellHSumByNorm M := by rw [hMeq]

theorem pentagonalWronskianCoeff_eq_jacobiThetaSquareCoeff_of_normShell_eq
    (N : ℕ)
    (h :
      normShellKSumByNorm (4 * N + 1) =
        normShellHSumByNorm (4 * N + 1)) :
    pentagonalWronskianCoeff N = jacobiThetaSquareCoeff N := by
  calc
    pentagonalWronskianCoeff N
        = fullNormShellKSum N / 4 := by
            rw [pentagonalWronskianCoeff_eq_expanded,
              pentagonalWronskianCoeffExpanded_eq_fullNormShellKSum_div]
    _ = normShellKSumByNorm (4 * N + 1) / 4 := by
            rw [normShellKSumByNorm_four_mul_add_one]
    _ = normShellHSumByNorm (4 * N + 1) / 4 := by
            rw [h]
    _ = (∑ z ∈ fullNormShell N, ((gaussH z : ℤ) : ℚ)) / 4 := by
            rw [normShellHSumByNorm_four_mul_add_one]
    _ = fullNormShellHQuarterSum N := by
            rw [fullNormShellHQuarterSum_eq_fullNormShell_sum_div]
    _ = jacobiThetaSquareCoeff N := by
            rw [jacobiThetaSquareCoeff_eq_fullNormShellHQuarterSum]



theorem coeff_pentagonal_wronskian_lhs (N : ℕ) :
    (pentagonal014SeriesPS ℚ * pentagonal023SeriesPS ℚ +
      5 * (pentagonal023SeriesPS ℚ * thetaOp (pentagonal014SeriesPS ℚ) -
           pentagonal014SeriesPS ℚ * thetaOp (pentagonal023SeriesPS ℚ))).coeff N =
      pentagonalWronskianCoeff N := by
  change
    (pentagonal014SeriesPS ℚ * pentagonal023SeriesPS ℚ +
      PowerSeries.C (5 : ℚ) *
        (pentagonal023SeriesPS ℚ * thetaOp (pentagonal014SeriesPS ℚ) -
          pentagonal014SeriesPS ℚ * thetaOp (pentagonal023SeriesPS ℚ))).coeff N =
      pentagonalWronskianCoeff N
  rw [map_add, PowerSeries.coeff_C_mul]
  simp [pentagonalWronskianCoeff, PowerSeries.coeff_mul, coeff_thetaOp]
  ring_nf

theorem coeff_jacobiThetaPS_sq (N : ℕ) :
    ((jacobiThetaPS ℚ)^2).coeff N = jacobiThetaSquareCoeff N := by
  simp [jacobiThetaSquareCoeff, pow_two, PowerSeries.coeff_mul]

/-- If the finite double-sum identity holds in every degree, the independent
pentagonal-level Wronskian follows immediately from Jacobi cube. -/
theorem wronskian_at_pentagonal_level_of_coeff_identity
    (hcoeff : ∀ N : ℕ, pentagonalWronskianCoeff N = jacobiThetaSquareCoeff N) :
    pentagonal014SeriesPS ℚ * pentagonal023SeriesPS ℚ +
      5 * (pentagonal023SeriesPS ℚ * thetaOp (pentagonal014SeriesPS ℚ) -
           pentagonal014SeriesPS ℚ * thetaOp (pentagonal023SeriesPS ℚ)) =
    (qPochInfPS ℚ) ^ 6 := by
  rw [qPochInfPS_pow_six_eq_jacobiThetaPS_pow_two]
  ext N
  rw [coeff_pentagonal_wronskian_lhs, coeff_jacobiThetaPS_sq, hcoeff N]











set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- The remaining independent mathematical core: the 5-string or recurrence
argument should prove this finite double-sum identity for every degree. -/
theorem pentagonalWronskianCoeff_eq_jacobiThetaSquareCoeff
    (N : ℕ) :
    pentagonalWronskianCoeff N = jacobiThetaSquareCoeff N := by
  apply pentagonalWronskianCoeff_eq_jacobiThetaSquareCoeff_of_normShell_eq
  exact normShellKSumByNorm_eq_normShellHSumByNorm_of_mod_four_one
    (4 * N + 1) (by omega)





/-- **Pentagonal-level Wronskian, independent of Chan 11.7 except for the
single coefficient identity above.** -/
theorem wronskian_at_pentagonal_level :
    pentagonal014SeriesPS ℚ * pentagonal023SeriesPS ℚ +
      5 * (pentagonal023SeriesPS ℚ * thetaOp (pentagonal014SeriesPS ℚ) -
           pentagonal014SeriesPS ℚ * thetaOp (pentagonal023SeriesPS ℚ)) =
    (qPochInfPS ℚ) ^ 6 := by
  exact wronskian_at_pentagonal_level_of_coeff_identity
    pentagonalWronskianCoeff_eq_jacobiThetaSquareCoeff

/-- The quintuple-product logarithmic-derivative identity in formal power
series form.  This is the divided version of the pentagonal Wronskian, with
division represented by multiplication by the inverse of `(X^5;X^5)_∞`. -/
theorem quintupleProduct_log_derivative_identity :
    (1 : ℚ⟦X⟧) + (5 : ℚ⟦X⟧) * (thetaLog P014 - thetaLog P023) =
      (qPochInfPS ℚ) ^ 5 * expandFiveQpochRat⁻¹ := by
  apply quintupleProduct_log_derivative_identity_of_wronskian
  simpa [P014, P023] using wronskian_at_pentagonal_level

end Ch15WronskianIndependent
end Pending
end RNotesQseries


