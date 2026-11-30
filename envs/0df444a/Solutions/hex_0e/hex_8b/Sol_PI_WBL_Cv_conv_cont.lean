-- Prove2me | solution 1 for PI.WBL.Cv.conv_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:45.68571+00:00
-- url     : https://prove2.me/submissions/7ecb6df9-7500-4d69-a01b-01d880103656

import Definitions.hex_c9.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PartAIff
import Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
import Theorems.hex_75.hex_11.Thm_PI_WBL_Cv_norm_beF_le
import Theorems.hex_c3.hex_5c.Thm_PI_WBL_Cv_conv_int
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_f9.Thm_PI_WBL_Eventually_mono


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
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H))
    (hG : GrpF k r z) (hπ : PiU z π) (hM : MeasF z π μW μN) (hD : DecayAt μW μN σ) :
    ∀ v : H, IsKFinHpk (k := k) (r := r) σ v → ∀ x : Wp,
      IsCWCont (k := k) (r := r) σ (fun w => be z c π μW μN σ w v x) := by
  intro v hv x
  obtain ⟨C, Ws, hWs, hb⟩ := hD v hv
  refine ⟨C * ‖x‖, Ws, hWs, fun w hw => ?_⟩
  have hint := (hb w hw).1
  have hF := conv_int z c π μW μN σ hG hπ hM hD w hw v hv
  have h1 : ‖be z c π μW μN σ w v x‖ ≤ ‖be z c π μW μN σ w v‖ * ‖x‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖be z c π μW μN σ w v‖ ≤ ∫ p, ‖beF z c π σ w v p‖ ∂(μW.prod μN) :=
    norm_integral_le_integral_norm _
  have h3 : ∫ p, ‖beF z c π σ w v p‖ ∂(μW.prod μN) ≤
      ∫ p, ‖⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ‖ ∂(μW.prod μN) :=
    integral_mono_ae hF.norm hint.norm (hM.1.mono (fun p hp => norm_beF_le z c π σ w v hG hπ p hp.1))
  have h4 := (hb w hw).2
  calc ‖be z c π μW μN σ w v x‖ ≤ ‖be z c π μW μN σ w v‖ * ‖x‖ := h1
    _ ≤ (C * (Ws.map fun W => ‖dsigW σ W w‖).sum) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (h2.trans (h3.trans h4)) (norm_nonneg _)
    _ = C * ‖x‖ * (Ws.map fun W => ‖dsigW σ W w‖).sum := by ring
end PI.WBL.Cv
