-- Prove2me | Definitions.hex_c2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineSpaceMorphismOfCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineSpaceMorphismOfCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:54:43.854602+00:00
-- url     : https://prove2.me/theorems/c2b7574a-90f3-5598-a48c-bab02d37797d
-- title:
--   Exists Affine Space Morphism Of Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Exists Affine Space Morphism Of Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineSpaceMorphismOfCoordinatesStatement.lean

import Mathlib
import Definitions.hex_6a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineSpaceMorphismOfCoordinates
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv


