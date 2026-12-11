-- Prove2me | Definitions.hex_cb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatFactorThroughLocalSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatFactorThroughLocalSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:11:45.898694+00:00
-- url     : https://prove2.me/theorems/cb3ae2ff-9481-555d-83b7-4f81ad37fde3
-- title:
--   Exists Faithfully Flat Factor Through Local Scheme Statement
-- statement:
--   Definitions and structural lemmas for Exists Faithfully Flat Factor Through Local Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFaithfullyFlatFactorThroughLocalSchemeStatement.lean

import Mathlib
import Definitions.hex_68.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatFactorThroughLocalScheme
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


