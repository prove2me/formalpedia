-- Prove2me | solution 1 for GlobalTheory.PrimInv.pos_orderTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:05:56.16635+00:00
-- url     : https://prove2.me/submissions/9732180e-26f4-4ea7-8952-38968479974d

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.PrimInv
theorem _root_.solution (X : HahnSeries ℚ Ω) (h : ∀ r ≤ 0, X.coeff r = 0) : 0 < X.orderTop := by
  by_cases hX : X = 0
  · simp [hX]
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.2 hX)
    have := HahnSeries.coeff_orderTop_ne hg.symm
    rw [← hg]
    exact WithTop.coe_lt_coe.2 (lt_of_not_ge fun hle => this (h g hle))
end GlobalTheory.PrimInv
