-- Prove2me | Definitions.hex_2d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_UniversalDiagonalOfTriangularPoints
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_UniversalDiagonalOfTriangularPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:16.102491+00:00
-- url     : https://prove2.me/theorems/2d6153ff-e803-5b06-b00f-c4f39a210fdb
-- title:
--   Universal Diagonal Of Triangular Points
-- statement:
--   Definitions and structural lemmas for Universal Diagonal Of Triangular Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/UniversalDiagonalOfTriangularPoints.lean

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_66.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinCrit
import Definitions.hex_06.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_DiagEq
import Definitions.hex_2d.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia UpperTheory.V.Pr


