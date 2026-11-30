-- Prove2me | solution 1 for GlobalTheory.T.twistedDualJumps_mem_windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:15:13.200989+00:00
-- url     : https://prove2.me/submissions/d40679b9-3f22-4451-8f62-6365b0301f18

import Mathlib
import Definitions.hex_e3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualJumpsMemWindows
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_0f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualJumpsMemWindowsStatement
import Theorems.hex_a2.hex_47.Thm_GlobalTheory_jT1_mem_window_of_bounded_v


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} (P : HCParam R) (j : Fin R.m) (s : Bool) (S η : ℝ), (∀ i, 0 ≤ ((P.v i : ℚ) : ℝ) ∧ ((P.v i : ℚ) : ℝ) ≤ S) → (∀ i, |((P.b i - P.e j : ℚ) : ℝ)| ≤ η) → ∀ u ∈ jT1 P j s, (if (!s) = true then szT P j s ≤ u ∧ u ≤ szT P j s + (⌊S⌋₊ : ℕ) else -szT P j s - (⌊S⌋₊ : ℕ) ≤ u ∧ u ≤ -szT P j s) ∨ |u| ≤ ((⌊η⌋₊ + R.t + 2 : ℕ) : ℤ) := by
  first | exact @GlobalTheory.jT1_mem_window_of_bounded_v | exact GlobalTheory.jT1_mem_window_of_bounded_v | (intros; apply GlobalTheory.jT1_mem_window_of_bounded_v <;> assumption)
end _root_.GlobalTheory.T
