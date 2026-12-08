-- Prove2me | solution 2 for GlobalTheory.KFinAvg.continuous_incKH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:25.345127+00:00
-- url     : https://prove2.me/submissions/16a42750-e8f3-4e9d-b79f-3881604fe0d0

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg
theorem solution (k r : ℕ) : Continuous (incKH k r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold incKH; first | fun_prop | continuity | measurability | simp_all | aesop)
