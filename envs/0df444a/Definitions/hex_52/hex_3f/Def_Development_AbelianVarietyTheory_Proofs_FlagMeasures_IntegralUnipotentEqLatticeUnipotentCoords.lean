-- Prove2me | Definitions.hex_52.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoords
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentEqLatticeUnipotentCoords
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:05:44.25674+00:00
-- url     : https://prove2.me/theorems/523f3521-5eea-58ba-a134-0bbc368945d5
-- title:
--   Integral Unipotent Eq Lattice Unipotent Coords
-- statement:
--   Definitions and structural lemmas for Integral Unipotent Eq Lattice Unipotent Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegralUnipotentEqLatticeUnipotentCoords.lean

import Mathlib
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordEquivSymmApply
import Definitions.hex_ec.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermitianIsometryMatrixIffMemIsometriesStatement
import Definitions.hex_c7.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFrameUnitriangularIffFlagPreservedStatement
import Definitions.hex_ec.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometrySubOneOrthogonalLeCoordinatesStatement
import Definitions.hex_56.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeCoordinatesImageIffPreservedStatement
import Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryCoordinateMatrixRealPlaceStatement
import Definitions.hex_fd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelTransportConjPlaceMatricesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom GlobalTheory.CovDomGrp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovDomGrp
end GlobalTheory.CovDomGrp


