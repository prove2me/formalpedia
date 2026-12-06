-- Prove2me | solution 2 for GlobalTheory.PMon.Gauss.RatioProp.inv_l_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:45:16.717185+00:00
-- url     : https://prove2.me/submissions/e6283cb5-bd12-4ff3-82ec-ab250f3406f5

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupMonomialHolderLogConvexStatement
import Definitions.hex_6e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisValuationSubEqIntMulRadiusStatement
import Definitions.hex_f4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisSubUnitLeDigitStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisRadiusPosDefiniteStatement
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatioProportionalTarget
import Theorems.hex_e1.hex_13.Thm_GlobalTheory_PMon_Gauss_RatioProp_one_lt_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
open GlobalTheory.PMon.Gauss.RatioProp
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PMon.Gauss.RatioProp
theorem _root_.solution : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by linarith [(one_lt_l : (1 : ℝ) < l)])
end GlobalTheory.PMon.Gauss.RatioProp
