-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.Frames.turn_kfin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:01.02213+00:00
-- url     : https://prove2.me/submissions/f5c0c9b6-d3ad-4904-9d09-efb383324cce

import Definitions.hex_fc.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesMeas
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Theorems.hex_fe.hex_d8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_UH_mul
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_65.hex_86.Thm_Formalism_MainNotions_S_Pv_Frames_tT_mem_UH
import Theorems.hex_36.hex_53.Thm_Formalism_MainNotions_S_Pv_Frames_tT_unitary
import Theorems.hex_37.hex_43.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_mem_UH
import Theorems.hex_65.hex_2c.Thm_Formalism_MainNotions_S_Pv_Frames_tTi_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Frames
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.Frames
theorem _root_.solution (L : LocBessel k r) (ka : ℝ) {f : Mx k r → (L.Wq →L[ℂ] L.Wp)} (hf : IsKFinCoefH L.σ f) :
    IsKFinCoefH (turnL L ka).σ (turnF L ka f) := by
  unfold IsKFinCoefH at hf ⊢
  obtain ⟨P, Q, hQ, hP, hf⟩ := hf
  have key : ∀ v : L.Hs, IsKFinHpk L.σ v → IsKFinHpk (fun x => L.σ (tT k r * x * tTi k r)) v := by
    intro v hv
    unfold IsKFinHpk at hv ⊢
    obtain ⟨S, hS, hvS, hinv⟩ := hv
    refine ⟨S, hS, hvS, fun g hg x hx => hinv _ ⟨?_, ?_⟩ x hx⟩
    · exact UH_mul (UH_mul (tT_mem_UH k r) hg.1) (tTi_mem_UH k r)
    · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (tT_unitary k r) hg.2) (tTi_unitary k r)
  exact ⟨P, Q, fun w => key _ (hQ w), fun x => key _ (hP x), fun g => hf _⟩
end Formalism.MainNotions.S.Pv.Frames
