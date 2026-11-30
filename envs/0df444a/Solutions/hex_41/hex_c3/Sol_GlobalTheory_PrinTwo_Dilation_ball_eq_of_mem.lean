-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.ball_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:29.565175+00:00
-- url     : https://prove2.me/submissions/cf7902d4-fc8c-430f-9c9c-432d4ec1d3ad

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution {c z : k} {r : kˣ} (h : z ∈ ball c r) : ball z r = ball c r := by
  have h' : valuation k (c - z) ≤ valuation k (r : k) := by
    rw [Valuation.map_sub_swap]; exact h
  ext y
  constructor
  · intro hy
    have := (valuation k).map_add (y - z) (z - c)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le hy (show valuation k (z - c) ≤ valuation k (r : k) from h))
  · intro hy
    have := (valuation k).map_add (y - c) (c - z)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le hy h')
end GlobalTheory.PrinTwo.Dilation
