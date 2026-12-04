-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.floor_le_six
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:13:04.417478+00:00
-- url     : https://prove2.me/submissions/c5fa29df-4de6-4bc3-8311-ffa267e711bb

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Wit
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
namespace GlobalTheory.Diag.PG.Wit
theorem _root_.solution {y : ℝ} (hy : 0 ≤ y) (h : y ^ 5 ≤ 16384) : ⌊y⌋₊ ≤ 6 := by
  apply Nat.le_of_lt_succ
  rw [Nat.floor_lt hy]
  by_contra hc
  have h7 : (7 : ℝ) ≤ y := by push_cast at hc; linarith [not_lt.1 hc]
  have h8 := pow_le_pow_left₀ (by norm_num) h7 5
  norm_num at h8
  linarith
end GlobalTheory.Diag.PG.Wit
