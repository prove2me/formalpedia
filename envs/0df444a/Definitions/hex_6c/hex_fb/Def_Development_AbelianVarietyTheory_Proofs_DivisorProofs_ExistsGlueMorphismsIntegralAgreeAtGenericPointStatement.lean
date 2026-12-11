-- Prove2me | Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueMorphismsIntegralAgreeAtGenericPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueMorphismsIntegralAgreeAtGenericPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:09:18.101614+00:00
-- url     : https://prove2.me/theorems/6cfb1c8f-f2f8-5bd0-9741-46e60bf791c3
-- title:
--   Exists Glue Morphisms Integral Agree At Generic Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Glue Morphisms Integral Agree At Generic Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueMorphismsIntegralAgreeAtGenericPointStatement.lean

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueMorphismsIntegralAgreeAtGenericPoint
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc


