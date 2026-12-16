-- Prove2me | Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverFiniteExtOfSymmetricStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverFiniteExtOfSymmetricStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:27:48.87177+00:00
-- url     : https://prove2.me/theorems/01258341-4175-5d11-8a21-103cfc490972
-- title:
--   Exists Uniformised Cover Finite Ext Of Symmetric Statement
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Cover Finite Ext Of Symmetric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedCoverFiniteExtOfSymmetricStatement.lean

import Mathlib
import Definitions.hex_4d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedCoverFiniteExtOfSymmetric
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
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


