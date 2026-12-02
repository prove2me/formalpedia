-- Prove2me | solution 1 for SquareMaximality.Dual.tappSquareFamilyLowerBound_of_halfPlaneTwoForestResistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:27:15.919865+00:00
-- url     : https://prove2.me/submissions/a90667eb-a511-40d9-a5f4-ec247c45c765

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Theorems.hex_e8.hex_40.Thm_SquareMaximality_Dual_HalfPlaneTwoForestResistanceBound_toHalfPlaneResistanceBound
import Theorems.hex_d9.hex_f4.Thm_SquareMaximality_Dual_tappSquareFamilyLowerBound_of_halfPlaneResistance


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {κ : ℝ} (h : HalfPlaneTwoForestResistanceBound κ) :
    TappSquareFamilyLowerBound κ :=
  tappSquareFamilyLowerBound_of_halfPlaneResistance
    h.toHalfPlaneResistanceBound
end SquareMaximality.Dual
