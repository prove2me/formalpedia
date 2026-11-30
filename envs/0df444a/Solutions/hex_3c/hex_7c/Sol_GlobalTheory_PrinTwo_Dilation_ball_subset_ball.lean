-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.ball_subset_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:33.826477+00:00
-- url     : https://prove2.me/submissions/aa8ed648-e4fa-4d5b-be06-eddd941fdf09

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
theorem _root_.solution {c : k} {s t : kˣ} (hc : c ∈ ball (0 : k) t)
    (hst : valuation k (s : k) ≤ valuation k (t : k)) : ball c s ⊆ ball (0 : k) t := by
  intro y hy
  have hc' : valuation k (c - 0) ≤ valuation k (t : k) := hc
  have := (valuation k).map_add (y - c) (c - 0)
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le (hy.trans hst) hc')
end GlobalTheory.PrinTwo.Dilation
