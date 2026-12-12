-- Prove2me | Definitions.hex_ad.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianOfLocalGroupsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianOfLocalGroupsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:58:46.92008+00:00
-- url     : https://prove2.me/theorems/ad3cbdbb-d7da-5200-bf53-5c0aa9c67791
-- title:
--   Extends To Semi Abelian Of Local Groups Statement
-- statement:
--   Definitions and structural lemmas for Extends To Semi Abelian Of Local Groups Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendsToSemiAbelianOfLocalGroupsStatement.lean

import Mathlib
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendsToSemiAbelianOfLocalGroups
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


