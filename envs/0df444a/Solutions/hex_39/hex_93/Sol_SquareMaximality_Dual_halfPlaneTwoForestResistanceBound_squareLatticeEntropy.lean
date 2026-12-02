-- Prove2me | solution 1 for SquareMaximality.Dual.halfPlaneTwoForestResistanceBound_squareLatticeEntropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:21:34.835975+00:00
-- url     : https://prove2.me/submissions/2aec6e1a-da52-494b-a6b0-124bcad04b20

import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Definitions.hex_e1.hex_91.Def_SquareMaximality_Inputs_MatrixTreeBridge
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Theorems.hex_9c.hex_24.Thm_SquareMaximality_Dual_canonicalHalfPlaneMultiplierLowerBound_squareLatticeEntropy
import Theorems.hex_a8.hex_15.Thm_SquareMaximality_Dual_halfPlaneTwoForestResistanceBound_of_canonical


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0}) :
    HalfPlaneTwoForestResistanceBound squareLatticeEntropy :=
  halfPlaneTwoForestResistanceBound_of_canonical hMatrixTree
    (canonicalHalfPlaneMultiplierLowerBound_squareLatticeEntropy hMatrixTree)
end SquareMaximality.Dual
