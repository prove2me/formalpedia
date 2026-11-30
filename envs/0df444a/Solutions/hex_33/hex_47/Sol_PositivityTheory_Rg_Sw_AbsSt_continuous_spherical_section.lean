-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.continuous_spherical_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:55:05.489854+00:00
-- url     : https://prove2.me/submissions/2b8751f2-683c-4dc2-84a2-02530ddaeaf7

import Mathlib
import Definitions.hex_ba.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TwistedScalarSection
import Definitions.hex_8f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DifferentiableSecondCayleyBlockDilation
import Theorems.hex_49.hex_bf.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_mR_cont
import Theorems.hex_4a.hex_e5.Thm_PositivityTheory_Rg_Sw_AbsSt_continuousAt_twisted_section
import Theorems.hex_8b.hex_23.Thm_PositivityTheory_Rg_Sw_AbsSt_tsb_det_ne
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (hD : CayleyBlocksInvertible) (n p q : ℕ) (e : ℤ) : Continuous (F0 p q e : GR n → ℂ) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have : (F0 p q e : GR n → ℂ) = twistedScalarSection p q e ∘ mR := rfl
  rw [this]
  exact (continuousAt_twisted_section p q e (mR g) (tsb_det_ne n g) (hD n g).1 (hD n g).2).comp (tsb_mR_cont n).continuousAt
end PositivityTheory.Rg.Sw.AbsSt
