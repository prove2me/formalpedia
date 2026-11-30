-- Prove2me | solution 1 for UpperTheory.Cb.StagedBaseChange.ringC_isColimit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:27.518142+00:00
-- url     : https://prove2.me/submissions/cf392c7b-fd5e-417d-ba2b-6973b1257c63

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
import Theorems.hex_b3.hex_b5.Thm_UpperTheory_Cb_StagedBaseChange_idx_directed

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
theorem _root_.solution (R1 : Subalgebra k Ω) (hR1 : R1.FG) : Nonempty (IsColimit (ringC R1)) := by
  haveI := idx_directed R1
  haveI : Nonempty (Idx R1) := ⟨⟨R1, le_rfl, hR1⟩⟩
  haveI : IsFiltered (Idx R1) := inferInstance
  haveI : ReflectsColimitsOfShape (Idx R1) (forget CommRingCat) := reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget CommRingCat) ?_⟩
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    let S : Idx R1 := ⟨R1 ⊔ Algebra.adjoin k {x}, le_sup_left,
      hR1.sup (Subalgebra.fg_def.2 ⟨{x}, Set.finite_singleton x, rfl⟩)⟩
    have hx : x ∈ S.1 := (le_sup_right : _ ≤ R1 ⊔ Algebra.adjoin k {x}) (Algebra.subset_adjoin rfl)
    exact ⟨S, ⟨x, hx⟩, rfl⟩
  · intro i j xi xj h
    refine ⟨⟨i.1 ⊔ j.1, i.2.1.trans le_sup_left, i.2.2.sup j.2.2⟩, homOfLE (le_sup_left (a := i.1)),
      homOfLE (le_sup_right (b := j.1)), ?_⟩
    apply Subtype.ext
    exact h
end UpperTheory.Cb.StagedBaseChange
