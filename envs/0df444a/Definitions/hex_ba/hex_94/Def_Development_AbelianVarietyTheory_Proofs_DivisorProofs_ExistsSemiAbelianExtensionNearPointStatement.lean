-- Prove2me | Definitions.hex_ba.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianExtensionNearPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianExtensionNearPointStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:34:33.396047+00:00
-- url     : https://prove2.me/theorems/ba94b556-9808-50f6-abba-c5c7ae196ba1
-- title:
--   Exists Semi Abelian Extension Near Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian Extension Near Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianExtensionNearPointStatement.lean

import Mathlib
import Definitions.hex_8a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianExtensionNearPoint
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


