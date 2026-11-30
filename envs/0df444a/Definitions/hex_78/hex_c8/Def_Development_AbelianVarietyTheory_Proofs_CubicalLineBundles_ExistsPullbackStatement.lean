-- Prove2me | Definitions.hex_78.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullbackStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:53:31.720723+00:00
-- url     : https://prove2.me/theorems/78c846a8-0b0c-5108-8d07-96e0f74110e6
-- title:
--   Exists Pullback Statement
-- statement:
--   Definitions and structural lemmas for Exists Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPullbackStatement.lean

import Mathlib
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM


