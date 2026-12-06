-- Prove2me | solution 1 for GlobalTheory.Amp.SchurBound.factor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:56.288714+00:00
-- url     : https://prove2.me/submissions/4d19654e-4597-4eea-a925-386ce2bb49dd

import Mathlib
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Definitions.hex_cf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarOnBesselSubgroupProdMapStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_c7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHilbertSchmidtNormSqBesselAmplitudeLeStatement
import Definitions.hex_b9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelSchurOfFormalDegreeDensityStatement
import Definitions.hex_ad.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEqStatement
import Definitions.hex_41.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableHsNormSqAmplitudeBesselUnitaryStatement
import Definitions.hex_e7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataBothAmplitudeSidesStatement
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHypsStatement
import Definitions.hex_fa.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableBcWeight
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.SchurBound
namespace GlobalTheory.Amp.SchurBound
theorem _root_.solution (b m T T' θ CT C1 C : ℝ) (r : ℕ) (hb : 1 ≤ b) (hm : 1 ≤ m) (hT0 : 0 < T) (hT0' : 0 < T')
    (hθ0 : 0 < θ) (hT : T ≤ b ^ (CT * m)) (hT' : T' ≤ b ^ (CT * m)) (hθ : θ ≤ b ^ (C1 * m ^ 2))
    (hC : 2 * |CT| + 2 * C1 ≤ C) : T * T' * θ ^ 2 / 2 ^ (r + 1) ≤ b ^ (C * m ^ 2) := by
  have hb0 : 0 < b := by linarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hx1 : CT * m ≤ |CT| * m ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self CT) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hm2 (abs_nonneg CT))
  have h1 : T * T' ≤ b ^ (2 * |CT| * m ^ 2) := by
    calc T * T' ≤ b ^ (CT * m) * b ^ (CT * m) := mul_le_mul hT hT' hT0'.le (Real.rpow_nonneg hb0.le _)
      _ = b ^ (CT * m + CT * m) := (Real.rpow_add hb0 _ _).symm
      _ ≤ b ^ (2 * |CT| * m ^ 2) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have h2 : θ ^ 2 ≤ b ^ (2 * C1 * m ^ 2) := by
    have hq : θ ^ 2 ≤ b ^ (C1 * m ^ 2) * b ^ (C1 * m ^ 2) := by nlinarith
    calc θ ^ 2 ≤ b ^ (C1 * m ^ 2) * b ^ (C1 * m ^ 2) := hq
      _ = b ^ (C1 * m ^ 2 + C1 * m ^ 2) := (Real.rpow_add hb0 _ _).symm
      _ = b ^ (2 * C1 * m ^ 2) := by ring_nf
  have h3 : T * T' * θ ^ 2 ≤ b ^ (C * m ^ 2) := by
    calc T * T' * θ ^ 2 ≤ b ^ (2 * |CT| * m ^ 2) * b ^ (2 * C1 * m ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hb0.le _)
      _ = b ^ (2 * |CT| * m ^ 2 + 2 * C1 * m ^ 2) := (Real.rpow_add hb0 _ _).symm
      _ ≤ b ^ (C * m ^ 2) := Real.rpow_le_rpow_of_exponent_le hb (by nlinarith [sq_nonneg m])
  have hpos : 0 ≤ T * T' * θ ^ 2 := mul_nonneg (mul_pos hT0 hT0').le (sq_nonneg θ)
  have h2r : (1 : ℝ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
  exact (div_le_self hpos h2r).trans h3
end GlobalTheory.Amp.SchurBound
