-- Prove2me | solution 1 for GlobalTheory.T.theta_integral_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:28:32.51586+00:00
-- url     : https://prove2.me/submissions/76d3dc77-aeed-4e80-99a3-2c2ad01ca21f

import Mathlib
import Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCount
import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCountStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_07.hex_d8.Thm_GlobalTheory_ThK_ThetaLinSum_I_finset_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (Ψ : ι → (Fin a × Fin (a + a') → AF F) → ℂ), (∀ i, Ψ i ∈ GlobalTheory.ThK.PolData B G.M) →
      ∀ h, G.M.I om (∑ i, z i • Ψ i) h = ∑ i, z i * G.M.I om (Ψ i) h := by
  first | exact @GlobalTheory.ThK.ThetaLinSum.I_finset_sum | exact GlobalTheory.ThK.ThetaLinSum.I_finset_sum | (intros; apply GlobalTheory.ThK.ThetaLinSum.I_finset_sum <;> assumption)
end _root_.GlobalTheory.T
