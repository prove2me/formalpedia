-- Prove2me | Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalGaloisCoverOfFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalGaloisCoverOfFiniteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:51:45.217478+00:00
-- url     : https://prove2.me/theorems/7ba4e0cb-0ff7-55f1-814d-2280d31bd894
-- title:
--   Exists Complete Normal Galois Cover Of Finite Statement
-- statement:
--   Definitions and structural lemmas for Exists Complete Normal Galois Cover Of Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteNormalGaloisCoverOfFiniteStatement.lean

import Mathlib
import Definitions.hex_73.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteNormalGaloisCoverOfFinite
import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


