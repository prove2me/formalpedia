-- Prove2me | Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePerfectAndCharStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePerfectAndCharStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:08.69017+00:00
-- url     : https://prove2.me/theorems/45c3ab26-85c4-547c-a051-47cf7528b986
-- title:
--   Residue Perfect And Char Statement
-- statement:
--   Definitions and structural lemmas for Residue Perfect And Char Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResiduePerfectAndCharStatement.lean

import Mathlib
import Definitions.hex_6b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResiduePerfectAndChar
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


