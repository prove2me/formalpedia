-- Prove2me | solution 1 for BaseChangeColon.foldr_diffStep_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:03:31.281985+00:00
-- url     : https://prove2.me/submissions/99337134-0437-48bf-8961-13faae1e0fbb

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProjIdealIndependentOfBasis
import Definitions.hex_f2.hex_08.Def_Development_WeilBound_CoreStatements_IdealCycleValues_FlagFrameOfPointIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open BaseChangeColon
namespace BaseChangeColon
theorem _root_.solution {K : Type} (l : List (K → ℤ)) (hl : (0 : K → ℤ) ∈ l) (h : (K → ℤ) → ℤ) :
    l.foldr diffStep h = 0 := by
  induction l with
  | nil => simp at hl
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hl with hb | hb
    · subst hb
      funext m
      simp [diffStep]
    · rw [ih hb]
      funext m
      simp [diffStep]
end BaseChangeColon
