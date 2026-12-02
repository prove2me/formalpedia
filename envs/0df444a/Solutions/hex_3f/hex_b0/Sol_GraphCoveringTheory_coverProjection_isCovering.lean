-- Prove2me | solution 1 for GraphCoveringTheory.coverProjection_isCovering
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:58.054884+00:00
-- url     : https://prove2.me/submissions/08d70f4d-eb6b-4761-b193-405644a1e009

import Mathlib.CategoryTheory.Action
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_d3.hex_fd.Def_GraphCoveringTheory_SchreierCover

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open GraphCoveringTheory
namespace GraphCoveringTheory
theorem _root_.solution (α : Type u) (A : Type u)
    [MulAction (FreeGroup α) A] :
    (coverProjection α A).IsCovering := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · let e := coverStarEquiv α A x
    have he : (coverProjection α A).star x =
        (e : Quiver.Star x → Quiver.Star (Rose.point : Rose α)) := by
      funext f
      rcases f with ⟨y, f⟩
      rfl
    rw [he]
    exact e.bijective
  · let e := coverCostarEquiv α A x
    have he : (coverProjection α A).costar x =
        (e : Quiver.Costar x → Quiver.Costar (Rose.point : Rose α)) := by
      funext f
      rcases f with ⟨y, f⟩
      rfl
    rw [he]
    exact e.bijective
end GraphCoveringTheory
