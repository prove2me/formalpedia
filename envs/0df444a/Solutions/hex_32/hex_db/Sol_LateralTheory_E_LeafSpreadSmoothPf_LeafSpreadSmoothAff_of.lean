-- Prove2me | solution 1 for LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmoothAff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:16.423141+00:00
-- url     : https://prove2.me/submissions/4983e21e-d804-4cc7-9654-9567d5cdc4d4

import Definitions.hex_6b.hex_c1.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent_LeafPropsDescendOf
import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Theorems.hex_33.hex_e4.Thm_LateralTheory_E_LeafSpreadSmoothPf_incl_incl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothPf
namespace LateralTheory.E.LeafSpreadSmoothPf
theorem _root_.solution (hA : LeafSpreadSmoothAffAt) : LeafSpreadSmoothAff := by
  intro k _ Ω _ _ R hR C D c q v hD hlfp hs hv
  obtain ⟨S, hRS, hSfg, hsm⟩ := hA k Ω R hR c q v hD hlfp hs hv
  refine ⟨S, hRS, hSfg, fun R' hSR' hRR' E q' r hE => ?_⟩
  have hw : r ≫ q = (q' ≫ incl hSR') ≫ incl hRS := by
    rw [Category.assoc, incl_incl]; exact hE.w
  have hsq : IsPullback (pullback.lift r (q' ≫ incl hSR') hw) q' (pullback.snd q (incl hRS)) (incl hSR') := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q (incl hRS))
    rw [pullback.lift_fst, incl_incl]; exact hE
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback hsq hsm
end LateralTheory.E.LeafSpreadSmoothPf
