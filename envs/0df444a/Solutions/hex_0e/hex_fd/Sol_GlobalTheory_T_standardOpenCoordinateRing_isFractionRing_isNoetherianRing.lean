-- Prove2me | solution 1 for GlobalTheory.T.standardOpenCoordinateRing_isFractionRing_isNoetherianRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:57:40.611314+00:00
-- url     : https://prove2.me/submissions/0eca26ca-3213-4e8a-9bd1-df6fbaecd1b5

import Mathlib
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoethe
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
import Theorems.hex_20.hex_2c.Thm_GlobalTheory_PD_rA_isFractionRing_isNoetherianRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (F : Type) [Field F] [Algebra k F] (d : ℕ) (x : Fin (d + 1) → F), IsPd k x → ∀ I : Finset (Fin (d + 1)), I.Nonempty → IsFractionRing (rA k x I) F ∧ IsNoetherianRing (rA k x I) := by
  first | (exact @GlobalTheory.PD.rA_isFractionRing_isNoetherianRing) | (exact GlobalTheory.PD.rA_isFractionRing_isNoetherianRing) | (intros; apply GlobalTheory.PD.rA_isFractionRing_isNoetherianRing  <;> assumption)
end _root_.GlobalTheory.T
