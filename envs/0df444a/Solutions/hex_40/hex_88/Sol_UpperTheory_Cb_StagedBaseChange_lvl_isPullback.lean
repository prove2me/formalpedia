-- Prove2me | solution 1 for UpperTheory.Cb.StagedBaseChange.lvl_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:25:42.943489+00:00
-- url     : https://prove2.me/submissions/6ed87242-1cb6-4c09-86c4-43f54c150814

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
open UpperTheory UpperTheory.Cb UpperTheory.Cb.StagedBaseChange
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
namespace UpperTheory.Cb.StagedBaseChange
theorem _root_.solution {A B D0 : Subalgebra k Ω} (hA : D0 ≤ A) (hB : D0 ≤ B) (hAB : A ≤ B)
    {D : Scheme.{0}} (q : D ⟶ Sp D0) :
    IsPullback (lvl hA hB hAB q) (pullback.snd q (incl hB)) (pullback.snd q (incl hA)) (incl hAB) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst q (incl hA)) (v₁₃ := q) (h₂₂ := incl hA) ?_
    (lvl_snd hA hB hAB q) (IsPullback.of_hasPullback q (incl hA))
  rw [lvl_fst, incl_comp hA hB hAB]
  exact IsPullback.of_hasPullback q (incl hB)
end UpperTheory.Cb.StagedBaseChange
