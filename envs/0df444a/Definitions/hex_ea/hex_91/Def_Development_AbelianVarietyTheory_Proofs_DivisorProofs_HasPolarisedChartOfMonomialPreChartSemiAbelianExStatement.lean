-- Prove2me | Definitions.hex_ea.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPolarisedChartOfMonomialPreChartSemiAbelianExStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPolarisedChartOfMonomialPreChartSemiAbelianExStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:20.196887+00:00
-- url     : https://prove2.me/theorems/ea917492-de6b-5efd-8f5a-471bef42d954
-- title:
--   Has Polarised Chart Of Monomial Pre Chart Semi Abelian Ex Statement
-- statement:
--   Definitions and structural lemmas for Has Polarised Chart Of Monomial Pre Chart Semi Abelian Ex Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasPolarisedChartOfMonomialPreChartSemiAbelianExStatement.lean

import Mathlib
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPolarisedChartOfMonomialPreChartSemiAbelianEx
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


