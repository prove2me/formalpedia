-- Prove2me | solution 1 for SquareMaximality.Boundary.isClosed_wordOfFaceWalk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:49:26.511506+00:00
-- url     : https://prove2.me/submissions/2835b0e9-40b1-49b2-9531-e6f6dd5246c1

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Theorems.hex_f4.hex_3b.Thm_SquareMaximality_Boundary_position_wordOfFaceWalk

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution {U : Finset LatticePoint}
    {z : {p // p ∈ U}} (p : (faceGraph U).Walk z z) :
    IsClosed (wordOfFaceWalk p) := by
  change total (wordOfFaceWalk p) = (0, 0)
  rw [← position_length]
  rw [position_wordOfFaceWalk p (le_refl _), p.getVert_length]
  exact sub_self _
end SquareMaximality.Boundary
