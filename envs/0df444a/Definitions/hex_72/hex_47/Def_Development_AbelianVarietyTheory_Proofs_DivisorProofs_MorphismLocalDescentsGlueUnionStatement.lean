-- Prove2me | Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:37:12.805934+00:00
-- url     : https://prove2.me/theorems/72471dc8-0054-547b-b3d0-b4f9684c854c
-- title:
--   Morphism Local Descents Glue Union Statement
-- statement:
--   Definitions and structural lemmas for Morphism Local Descents Glue Union Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismLocalDescentsGlueUnionStatement.lean

import Mathlib
import Definitions.hex_53.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnion
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_dd.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentOfEqualisedProperCoverNormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


