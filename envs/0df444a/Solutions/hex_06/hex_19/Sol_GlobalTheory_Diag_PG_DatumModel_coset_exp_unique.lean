-- Prove2me | solution 1 for GlobalTheory.Diag.PG.DatumModel.coset_exp_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:41:09.333487+00:00
-- url     : https://prove2.me/submissions/a54d7fdb-11fe-486f-ae96-deb399a1a4af

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab
namespace GlobalTheory.Diag.PG.DatumModel
theorem _root_.solution {R : Ranks} {H H' : Host R} {J J' : ℕ} (h : TopsCoset H J) (h' : TopsCoset H' J') : J = J' := by
  have a : 2 ^ J < 2 ^ (J' + 1) := by rw [pow_succ']; exact h.hi.trans_lt h'.lo
  have b : 2 ^ J' < 2 ^ (J + 1) := by rw [pow_succ']; exact h'.hi.trans_lt h.lo
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 a
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 b
  omega
end GlobalTheory.Diag.PG.DatumModel
