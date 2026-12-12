-- Prove2me | Definitions.hex_08.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:26:14.80783+00:00
-- url     : https://prove2.me/theorems/089a9b19-1ea4-590d-a9e3-ba1cd1873a72
-- title:
--   Uniformised Group Galois Map Unique Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Group Galois Map Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupGaloisMapUniqueStatement.lean

import Mathlib
import Definitions.hex_9c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUnique
import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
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


