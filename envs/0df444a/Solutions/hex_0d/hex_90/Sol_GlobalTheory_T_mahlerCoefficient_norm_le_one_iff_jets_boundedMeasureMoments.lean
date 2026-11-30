-- Prove2me | solution 1 for GlobalTheory.T.mahlerCoefficient_norm_le_one_iff_jets_boundedMeasureMoments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:25:15.938849+00:00
-- url     : https://prove2.me/submissions/e984d0aa-c410-4f53-b402-dc820e413118

import Mathlib
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement
import Theorems.hex_c7.hex_76.Thm_GlobalTheory_MomCrit_momInt_iff_norm_mahler_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (κ : Type) [Fintype κ] (v : κ → V) (G : V → ℂ), ContDiff ℂ ⊤ G → (MomInt ι v G ↔ ∀ n, ‖ι (mahler v G n)‖ ≤ 1) := by
  first | exact @GlobalTheory.MomCrit.momInt_iff_norm_mahler_le | exact GlobalTheory.MomCrit.momInt_iff_norm_mahler_le | (intros; apply GlobalTheory.MomCrit.momInt_iff_norm_mahler_le <;> assumption)
end _root_.GlobalTheory.T
