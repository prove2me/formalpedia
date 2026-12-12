-- Prove2me | Definitions.hex_cf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenBetweenFinsetAndOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenBetweenFinsetAndOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:26.255057+00:00
-- url     : https://prove2.me/theorems/cf9b4f3d-f8df-570e-ab5d-4fef35aad1ff
-- title:
--   Exists Basic Open Between Finset And Open Statement
-- statement:
--   Definitions and structural lemmas for Exists Basic Open Between Finset And Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenBetweenFinsetAndOpenStatement.lean

import Mathlib
import Definitions.hex_d9.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenBetweenFinsetAndOpen
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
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


