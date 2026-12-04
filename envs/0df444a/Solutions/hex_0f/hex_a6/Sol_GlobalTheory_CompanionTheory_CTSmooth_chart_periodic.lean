-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTSmooth.chart_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:13:22.751781+00:00
-- url     : https://prove2.me/submissions/7d1dc1c6-67d1-4faa-bcef-250ec8907896

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Theorems.hex_3f.hex_db.Thm_GlobalTheory_CompanionTheory_CTSmooth_chart_left
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f1.hex_92.Thm_GlobalTheory_CuspRep_JointCont_chart_mul_finGL_of_fix
import Theorems.hex_ba.hex_81.Thm_GlobalTheory_CuspRep_JointCont_continuous_finPart
import Theorems.hex_07.hex_31.Thm_GlobalTheory_CuspRep_JointCont_continuous_infPart
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_CuspRep_JointCont_unip_mul_eq
import Theorems.hex_fd.hex_8b.Thm_GlobalTheory_CuspRep_unip_add
import Theorems.hex_12.hex_c8.Thm_GlobalTheory_CuspRep_unip_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Topology Filter Metric
open GlobalTheory.CuspRep.JointCont (finPart infPart unip_mul_eq continuous_infPart continuous_finPart chart_mul_finGL_of_fix)
open GlobalTheory.ThetaPull (invL invL_smooth)
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTSmooth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CompanionTheory.CTSmooth
theorem _root_.solution {φ : Sm E a} (hφ : LO φ) (g : GA E a) (q : BlockIx a r → E) (x : BlockIx a r → Ad E) :
    chart φ.1 (unip ((fun p => algebraMap E (Ad E) (q p)) + x) * g) = chart φ.1 (unip x * g) := by
  rw [unip_add, unip_algebraMap, mul_assoc, chart_left hφ]
end GlobalTheory.CompanionTheory.CTSmooth
