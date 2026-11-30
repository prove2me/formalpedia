-- Prove2me | solution 1 for GlobalTheory.long_clusters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:29.020638+00:00
-- url     : https://prove2.me/submissions/e0d7226f-acad-494c-8baf-b2ccb930a463

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostTwoThickInWindowLongOrbitStatement
import Definitions.hex_f3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CyclicWordMarkedClustersOfAtMostTwoInWindowStatement
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LongOrbitThickLettersClustersAndLength
import Theorems.hex_22.hex_0d.Thm_GlobalTheory_T_atMostTwoThick_in_window_long_orbit
import Theorems.hex_68.hex_bd.Thm_GlobalTheory_T_cyclicWord_markedClusters_of_atMostTwoInWindow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG) (j : ℕ), 4 * H.Lw < orderOf φ.2 → 1 ≤ j →
    2 * j + 2 ≤ H.Lw →
    Clusters (fun i : ZMod (orderOf φ) => Thick H (letter τ φ i)) j ∧ j + 1 ≤ orderOf φ := by
  intro R H τ φ j h4 hj hjL
  have hpos : 0 < orderOf φ := orderOf_pos φ
  have hdvd : orderOf φ.2 ∣ orderOf φ := orderOf_snd_dvd_orderOf
  have hle : orderOf φ.2 ≤ orderOf φ := Nat.le_of_dvd hpos hdvd
  have hw := GlobalTheory.T.atMostTwoThick_in_window_long_orbit H τ φ h4
  refine ⟨GlobalTheory.T.cyclicWord_markedClusters_of_atMostTwoInWindow _ H.Lw j hj (by omega) (by omega) hw, by omega⟩
end GlobalTheory
