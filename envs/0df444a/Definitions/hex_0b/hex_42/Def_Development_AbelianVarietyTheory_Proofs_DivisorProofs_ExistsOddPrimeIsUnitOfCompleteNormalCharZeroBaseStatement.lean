-- Prove2me | Definitions.hex_0b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeIsUnitOfCompleteNormalCharZeroBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeIsUnitOfCompleteNormalCharZeroBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:26:18.793306+00:00
-- url     : https://prove2.me/theorems/0b42f27e-5351-5401-8519-5d3339a8240b
-- title:
--   Exists Odd Prime Is Unit Of Complete Normal Char Zero Base Statement
-- statement:
--   Definitions and structural lemmas for Exists Odd Prime Is Unit Of Complete Normal Char Zero Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOddPrimeIsUnitOfCompleteNormalCharZeroBaseStatement.lean

import Mathlib
import Definitions.hex_7c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeIsUnitOfCompleteNormalCharZeroBase
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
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


