-- Prove2me | Definitions.hex_0c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedTrivialLocusRigidifiedBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedTrivialLocusRigidifiedBundleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:57:13.355736+00:00
-- url     : https://prove2.me/theorems/0c166719-638f-572f-86b4-bfd742c376ff
-- title:
--   Is Closed Trivial Locus Rigidified Bundle Statement
-- statement:
--   Definitions and structural lemmas for Is Closed Trivial Locus Rigidified Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedTrivialLocusRigidifiedBundleStatement.lean

import Mathlib
import Definitions.hex_ae.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedTrivialLocusRigidifiedBundle
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj


