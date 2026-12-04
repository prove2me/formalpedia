-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Wit.rcd_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:16:23.196502+00:00
-- url     : https://prove2.me/submissions/278c88cf-d409-4451-8abb-109de65fddd0

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Theorems.hex_d2.hex_8e.Thm_GlobalTheory_Diag_PG_Wit_place_rows
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_Diag_PG_Wit_rcd_rows
import Theorems.hex_69.hex_da.Thm_GlobalTheory_Diag_PG_Wit_even_of_const
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Diag_PG_Wit_even_card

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
theorem _root_.solution (H : Host R) (A : Arith H) (G : LocalGap H) (N : Num R x eps Del h) (Gam : ℝ) (hG : 1 < Gam) {J : ℕ}
    (hJ : TopsCoset H J) (hm : 2 * R.m ≤ 2 ^ R.e) :
    OneScale (rcd H A G N Gam hG) x eps (2 * (R.m : ℝ) * h) ∧ Nodes (rcd H A G N Gam hG) x eps ∧
      EvenCentres (rcd H A G N Gam hG) ∧ DelInt (rcd H A G N Gam hG) := by
  obtain ⟨r1, r2⟩ := rcd_rows H A G N Gam hG
  obtain ⟨o, n, -⟩ := place_rows (rcd H A G N Gam hG) N rfl r1 r2
  exact ⟨o, n, even_of_const _ _ _ r1 r2 (even_card hJ hm), Del, rfl⟩
end GlobalTheory.Diag.PG.Wit
