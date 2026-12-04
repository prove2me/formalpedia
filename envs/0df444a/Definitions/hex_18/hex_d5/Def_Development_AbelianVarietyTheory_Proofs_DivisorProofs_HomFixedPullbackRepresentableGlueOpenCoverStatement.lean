-- Prove2me | Definitions.hex_18.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepresentableGlueOpenCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepresentableGlueOpenCoverStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:48:59.829052+00:00
-- url     : https://prove2.me/theorems/18d59ffb-c9f4-5183-b379-6177cb4ed2a4
-- title:
--   Hom Fixed Pullback Representable Glue Open Cover Statement
-- statement:
--   Definitions and structural lemmas for Hom Fixed Pullback Representable Glue Open Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomFixedPullbackRepresentableGlueOpenCoverStatement.lean

import Mathlib
import Definitions.hex_4b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomFixedPullbackRepresentableGlueOpenCover
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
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


