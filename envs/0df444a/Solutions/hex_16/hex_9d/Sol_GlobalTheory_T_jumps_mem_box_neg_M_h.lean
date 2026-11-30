-- Prove2me | solution 1 for GlobalTheory.T.jumps_mem_box_neg_M_h
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:43:03.905847+00:00
-- url     : https://prove2.me/submissions/c102f8d1-8310-4ab9-931f-e6165c1455df

import Mathlib
import Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpsMemBoxNegMH
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_be.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpsMemBoxNegMHStatement
import Theorems.hex_fc.hex_91.Thm_GlobalTheory_HTW_WordData_jumps_mem_box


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
theorem _root_.solution : ∀ {n : ℕ} (W : WordData n), (∀ i, 0 ≤ W.sz i) → W.T1 → ∀ i, ∀ u ∈ W.J1 i, -(W.Mi i : ℤ) ≤ u ∧ u ≤ W.hi i := by
  first | exact @GlobalTheory.HTW.WordData.jumps_mem_box | exact GlobalTheory.HTW.WordData.jumps_mem_box | (intros; apply GlobalTheory.HTW.WordData.jumps_mem_box <;> assumption)
end _root_.GlobalTheory.T
