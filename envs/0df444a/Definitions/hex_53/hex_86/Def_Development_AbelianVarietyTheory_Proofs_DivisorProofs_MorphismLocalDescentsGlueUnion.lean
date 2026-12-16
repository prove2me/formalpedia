-- Prove2me | Definitions.hex_53.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismLocalDescentsGlueUnion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:17:35.834044+00:00
-- url     : https://prove2.me/theorems/53869235-c207-5f6d-98a6-1ecdd4124e74
-- title:
--   Morphism Local Descents Glue Union
-- statement:
--   Definitions and structural lemmas for Morphism Local Descents Glue Union, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismLocalDescentsGlueUnion.lean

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
namespace GlobalTheory.MorDescent
end GlobalTheory.MorDescent


