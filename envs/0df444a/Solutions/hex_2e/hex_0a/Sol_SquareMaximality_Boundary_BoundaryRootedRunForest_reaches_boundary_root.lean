-- Prove2me | solution 1 for SquareMaximality.Boundary.BoundaryRootedRunForest.reaches_boundary_root
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:27.250588+00:00
-- url     : https://prove2.me/submissions/b69c05ad-f021-4116-bd88-d1a4c8267f34

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open SquareMaximality.Boundary.BoundaryRootedRunForest
variable {R S : ℕ} {V : Finset LatticePoint}
namespace SquareMaximality.Boundary.BoundaryRootedRunForest
theorem _root_.solution (F : BoundaryRootedRunForest R S V)
    (v : RunVertex R S V) :
    ∃ r, (fullVerticalRunGraph R S V).Reachable v r ∧ IsBoundaryRoot r := by
  induction h : F.depth v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      by_cases hv : F.parent v = v
      · exact ⟨v, SimpleGraph.Reachable.refl v, F.root_boundary v hv⟩
      · have hlt : F.depth (F.parent v) < n := by
          rw [← h]
          exact F.depth_parent_lt v hv
        rcases ih (F.depth (F.parent v)) hlt (F.parent v) rfl with ⟨r, hr, hroot⟩
        have hedge : (fullVerticalRunGraph R S V).Adj v (F.parent v) :=
          (F.parent_step v).resolve_left hv |>.symm
        exact ⟨r, hedge.reachable.trans hr, hroot⟩
end SquareMaximality.Boundary.BoundaryRootedRunForest
