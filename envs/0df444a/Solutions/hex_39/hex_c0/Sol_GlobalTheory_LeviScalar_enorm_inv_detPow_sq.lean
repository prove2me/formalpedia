-- Prove2me | solution 1 for GlobalTheory.LeviScalar.enorm_inv_detPow_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:11.404199+00:00
-- url     : https://prove2.me/submissions/5c483cd0-924f-4223-8448-0e13761c52cd

import Mathlib
import Definitions.hex_02.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CompatibleThetaRestrictions
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_df.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviElementScalesRestrictionNormSqAbsDetStatement
import Definitions.hex_26.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionDownWittTowerSurjectiveStatement
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertie
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_f5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionEqZeroOfMeanSquareZero
import Definitions.hex_bd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionsSquareIntegrableHeisenbergUnitary
import Definitions.hex_22.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWittTowerIntertwinesLeviWeilRep
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_LeviScalar_absE_ne_zero
import Theorems.hex_1b.hex_df.Thm_GlobalTheory_LeviScalar_detPow_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped GlobalTheory.MixModel
open GlobalTheory GlobalTheory.LeviScalar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
namespace GlobalTheory.LeviScalar
theorem _root_.solution {t : ℕ} (a : GL (Fin t) (AE D)) (n : ℕ) :
    ‖((GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n : ℂ))⁻¹‖ₑ ^ 2 *
      (GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ENNReal) ^ n = 1 := by
  have ht : (0 : ℝ) < (GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ℝ) :=
    NNReal.coe_pos.2 (pos_iff_ne_zero.2 (absE_ne_zero _))
  have hd : 0 < GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n := detPow_pos a n
  have hsq : (GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n) ^ 2 =
      (GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ℝ) ^ n := by
    unfold GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le, ← Real.rpow_natCast _ n]
    congr 1
    push_cast
    ring
  have hn : ‖((GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n : ℂ))⁻¹‖ₑ = ENNReal.ofReal (GlobalTheory.IndefiniteRowSideFullHecke.WittDecompositions.detPow a n)⁻¹ := by
    rw [← ofReal_norm_eq_enorm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le]
  rw [hn, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (inv_nonneg.2 hd.le),
    ← ENNReal.ofReal_pow ht.le, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hd.le) _), ← hsq, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hd.ne'), ENNReal.ofReal_one]
end GlobalTheory.LeviScalar
