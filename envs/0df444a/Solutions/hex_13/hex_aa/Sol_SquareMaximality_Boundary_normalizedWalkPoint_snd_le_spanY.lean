-- Prove2me | solution 1 for SquareMaximality.Boundary.normalizedWalkPoint_snd_le_spanY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:39:59.421723+00:00
-- url     : https://prove2.me/submissions/72d2667d-d6ee-4fc2-9e35-e10130adc29f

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
    (normalizedWalkPoint ω p).2 ≤ spanY ω := by
  have hpY : p.2 ∈ visitedY ω := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hmin : walkMinY ω ≤ p.2 := Finset.min'_le _ _ hpY
  have hmax : p.2 ≤ walkMaxY ω := Finset.le_max' _ _ hpY
  change (p.2 - walkMinY ω).toNat ≤
    (walkMaxY ω - walkMinY ω).toNat
  exact Int.toNat_le_toNat (sub_le_sub_right hmax (walkMinY ω))
end SquareMaximality.Boundary
