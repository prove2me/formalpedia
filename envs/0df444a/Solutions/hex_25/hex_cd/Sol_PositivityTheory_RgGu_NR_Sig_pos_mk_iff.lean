-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.Sig.pos_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:20.448116+00:00
-- url     : https://prove2.me/submissions/2fd8c4c6-d520-43f0-909f-92d30faed812

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_6f.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_PosMkIff
import Theorems.hex_4b.hex_53.Thm_PositivityTheory_RgGu_NR_Sig_mk_apply
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Module
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.Sig
variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
namespace PositivityTheory.RgGu.NR.Sig
theorem _root_.solution (M : Fin (finrank ℂ W) → Fin (finrank ℂ W) → ℂ) :
    (∀ v : W, v ≠ 0 → 0 < ((mk M : Sq W) v v).re) ↔ ∀ c, c ≠ 0 → 0 < (qf M c c).re := by
  constructor
  · intro h c hc
    have := h ((ef W).symm c) (((ef W).symm.map_ne_zero_iff).2 hc)
    rwa [mk_apply, LinearEquiv.apply_symm_apply] at this
  · intro h v hv
    rw [mk_apply]
    exact h _ ((LinearEquiv.map_ne_zero_iff _).2 hv)
end PositivityTheory.RgGu.NR.Sig
