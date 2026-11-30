-- Prove2me | solution 1 for PI.WBL.Cv.BeC.cont_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:00:44.22057+00:00
-- url     : https://prove2.me/submissions/367f17fb-65c5-4065-9f43-ae89e88b1d08

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_75.hex_11.Thm_PI_WBL_Cv_norm_beF_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) {V : H → Prop}
    (hG : GrpF k r z) (hπ : PiU z π) (hM : MeasF z π μW μN) (hD : DecayOn μW μN σ V) :
    ∀ v : H, V v → ∀ x : Wp, IsCWCont (k := k) (r := r) σ (fun w => be z c π μW μN σ w v x) := by
  intro v hv x
  obtain ⟨C, Ws, hWs, hb⟩ := hD v hv
  refine ⟨‖x‖ * C, Ws, hWs, fun w hw => ?_⟩
  have hi := (hb w hw).1
  have hI : ‖be z c π μW μN σ w v‖ ≤ ∫ p, ‖⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ‖ ∂(μW.prod μN) := by
    calc ‖be z c π μW μN σ w v‖ ≤ ∫ p, ‖beF z c π σ w v p‖ ∂(μW.prod μN) :=
          norm_integral_le_integral_norm _
      _ ≤ _ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.norm ?_
          filter_upwards [hM.1] with p hp
          exact norm_beF_le z c π σ w v hG hπ p hp.1
  calc ‖be z c π μW μN σ w v x‖ ≤ ‖be z c π μW μN σ w v‖ * ‖x‖ := (be z c π μW μN σ w v).le_opNorm x
    _ ≤ (C * (Ws.map fun W => ‖dsigW σ W w‖).sum) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hI.trans (hb w hw).2) (norm_nonneg _)
    _ = ‖x‖ * C * (Ws.map fun W => ‖dsigW σ W w‖).sum := by ring
end PI.WBL.Cv.BeC
