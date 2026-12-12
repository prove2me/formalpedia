-- Prove2me | Definitions.hex_46.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfFiniteFreeBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfFiniteFreeBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:51:40.236187+00:00
-- url     : https://prove2.me/theorems/46749e39-8e4c-54bb-93c1-9218cf6956ac
-- title:
--   Exists Nonzero Section Of Finite Free Base Change Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Section Of Finite Free Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroSectionOfFiniteFreeBaseChangeStatement.lean

import Mathlib
import Definitions.hex_0c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionOfFiniteFreeBaseChange
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


