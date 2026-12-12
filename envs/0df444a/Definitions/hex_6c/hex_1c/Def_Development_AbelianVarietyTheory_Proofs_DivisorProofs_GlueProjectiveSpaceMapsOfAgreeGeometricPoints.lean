-- Prove2me | Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueProjectiveSpaceMapsOfAgreeGeometricPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueProjectiveSpaceMapsOfAgreeGeometricPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:28:34.09471+00:00
-- url     : https://prove2.me/theorems/6c1cace4-d17c-5151-8e23-0f1ec7397149
-- title:
--   Glue Projective Space Maps Of Agree Geometric Points
-- statement:
--   Definitions and structural lemmas for Glue Projective Space Maps Of Agree Geometric Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueProjectiveSpaceMapsOfAgreeGeometricPoints.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaGlue
end GlobalTheory.ThetaGlue


