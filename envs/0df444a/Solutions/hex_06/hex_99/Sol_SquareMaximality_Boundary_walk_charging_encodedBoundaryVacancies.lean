-- Prove2me | solution 1 for SquareMaximality.Boundary.walk_charging_encodedBoundaryVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:49:15.099292+00:00
-- url     : https://prove2.me/submissions/3a614d9d-4dbd-458c-a48f-9f371f0c39e3

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Theorems.hex_7d.hex_36.Thm_SquareMaximality_Boundary_walk_charging
import Theorems.hex_97.hex_f1.Thm_SquareMaximality_Boundary_boundaryVacancies_subset
import Theorems.hex_50.hex_e1.Thm_SquareMaximality_Boundary_encodedVacancies_subset_grid
import Theorems.hex_0b.hex_8c.Thm_SquareMaximality_Boundary_slidingWindowInjection_encodedBoundaryVacancies


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    {n : ℕ} (R S : ℕ) (A : Finset Point) (ω : Word n) :
    (walkMeetingStarts R S
      (boundaryVacancies R S (encodedVacancies R S A)) ω).card ≤
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        (spanX ω + 1) * horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        (spanY ω + 1) * verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) := by
  apply walk_charging
  · exact (boundaryVacancies_subset R S _).trans
      (encodedVacancies_subset_grid R S A)
  · exact slidingWindowInjection_encodedBoundaryVacancies
      R S (spanX ω + 1) A
end SquareMaximality.Boundary
