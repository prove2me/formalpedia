-- Prove2me | solution 1 for LateralTheory.E.LeafSpreadSeparatedPf.sep_of_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:12:49.651315+00:00
-- url     : https://prove2.me/submissions/a9ef4c88-7bdd-41ca-943c-db8f3b2be71a

import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
import Theorems.hex_2b.hex_f5.Thm_LateralTheory_E_LeafSpreadSeparatedPf_incl_comp
import Theorems.hex_85.hex_73.Thm_LateralTheory_E_LeafPropsDescendPf_BaseChange_sq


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
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSeparatedPf
namespace LateralTheory.E.LeafSpreadSeparatedPf
theorem _root_.solution {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {R S R' : Subalgebra k Ω} (h : R ≤ S)
    (hS : S ≤ R') (hR : R ≤ R') {D E : Scheme.{0}} (q : D ⟶ Sp R) [IsSeparated (pullback.snd q (incl h))]
    (q' : E ⟶ Sp R') (r : E ⟶ D) (hE : IsPullback r q' q (incl hR)) : IsSeparated q' := by
  have hc : r ≫ q = (q' ≫ incl hS) ≫ incl h := by
    rw [Category.assoc, incl_comp]; exact hE.w
  have outer : IsPullback (pullback.lift r (q' ≫ incl hS) hc ≫ pullback.fst q (incl h)) q' q
      (incl hS ≫ incl h) := by
    rw [pullback.lift_fst, incl_comp]; exact hE
  have sq := IsPullback.of_right outer (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q (incl h))
  exact MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
end LateralTheory.E.LeafSpreadSeparatedPf
