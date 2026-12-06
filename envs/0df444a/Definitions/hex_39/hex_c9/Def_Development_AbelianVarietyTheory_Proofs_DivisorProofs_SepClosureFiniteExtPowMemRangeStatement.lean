-- Prove2me | Definitions.hex_39.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepClosureFiniteExtPowMemRangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepClosureFiniteExtPowMemRangeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T18:58:23.81669+00:00
-- url     : https://prove2.me/theorems/39c9086f-b4b9-5323-baf6-ac242e97fb47
-- title:
--   Sep Closure Finite Ext Pow Mem Range Statement
-- statement:
--   Definitions and structural lemmas for Sep Closure Finite Ext Pow Mem Range Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SepClosureFiniteExtPowMemRangeStatement.lean

import Mathlib
import Definitions.hex_25.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepClosureFiniteExtPowMemRange
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory


