-- Prove2me | solution 1 for SquareMaximality.Boundary.normalizedWalkPoint_fst_le_spanX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:39:46.967465+00:00
-- url     : https://prove2.me/submissions/afdaa66b-4f45-499c-a1f6-56c8b3d27f15

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    {n : ℕ} (ω : Word n) {p : Point} (hp : p ∈ partialSums ω) :
    (normalizedWalkPoint ω p).1 ≤ spanX ω := by
  have hpX : p.1 ∈ visitedX ω := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hmin : walkMinX ω ≤ p.1 := Finset.min'_le _ _ hpX
  have hmax : p.1 ≤ walkMaxX ω := Finset.le_max' _ _ hpX
  change (p.1 - walkMinX ω).toNat ≤
    (walkMaxX ω - walkMinX ω).toNat
  exact Int.toNat_le_toNat (sub_le_sub_right hmax (walkMinX ω))
end SquareMaximality.Boundary
