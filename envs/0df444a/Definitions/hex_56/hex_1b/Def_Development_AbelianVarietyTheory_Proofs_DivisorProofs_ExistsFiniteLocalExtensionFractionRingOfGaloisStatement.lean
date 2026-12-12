-- Prove2me | Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteLocalExtensionFractionRingOfGaloisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteLocalExtensionFractionRingOfGaloisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:06:06.205837+00:00
-- url     : https://prove2.me/theorems/561b5c65-7db6-50f2-bdd4-dab11664f8c3
-- title:
--   Exists Finite Local Extension Fraction Ring Of Galois Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Local Extension Fraction Ring Of Galois Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteLocalExtensionFractionRingOfGaloisStatement.lean

import Mathlib
import Definitions.hex_a7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteLocalExtensionFractionRingOfGalois
import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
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


