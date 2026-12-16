-- Prove2me | Definitions.hex_f4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapOneStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:15:58.404046+00:00
-- url     : https://prove2.me/theorems/f48f44b4-59b1-5eab-ad76-abe296b782e9
-- title:
--   Uniformised Group Galois Map One Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Group Galois Map One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupGaloisMapOneStatement.lean

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapOne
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


