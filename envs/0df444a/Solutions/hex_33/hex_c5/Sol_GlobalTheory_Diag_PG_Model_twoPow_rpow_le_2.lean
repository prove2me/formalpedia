-- Prove2me | solution 2 for GlobalTheory.Diag.PG.Model.twoPow_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:11:37.049659+00:00
-- url     : https://prove2.me/submissions/265b3af1-6745-4c80-b3ca-f7b351e63f8d

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Diag_PG_Wit_twoPow_rpow_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}
theorem solution {N n : ℕ} {c : ℝ} (h : (N : ℝ) * c ≤ n) : P N ^ c ≤ P n := by
  simp only [P]
  rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) n]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
