-- Prove2me | Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCompatOfCompatOverFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCompatOfCompatOverFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:47:16.513788+00:00
-- url     : https://prove2.me/theorems/390072a2-102f-5e7e-beb1-ddcb11e2ea24
-- title:
--   Torus Compat Of Compat Over Field Statement
-- statement:
--   Definitions and structural lemmas for Torus Compat Of Compat Over Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusCompatOfCompatOverFieldStatement.lean

import Mathlib
import Definitions.hex_62.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCompatOfCompatOverField
import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Poinc.FibLat GlobalTheory.Poinc.Eq8


