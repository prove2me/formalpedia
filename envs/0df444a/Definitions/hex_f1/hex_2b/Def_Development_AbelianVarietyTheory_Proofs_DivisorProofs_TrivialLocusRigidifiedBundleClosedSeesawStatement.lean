-- Prove2me | Definitions.hex_f1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialLocusRigidifiedBundleClosedSeesawStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialLocusRigidifiedBundleClosedSeesawStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:13.671352+00:00
-- url     : https://prove2.me/theorems/f12b5474-5395-5143-bb9b-7e50240977b3
-- title:
--   Trivial Locus Rigidified Bundle Closed Seesaw Statement
-- statement:
--   Definitions and structural lemmas for Trivial Locus Rigidified Bundle Closed Seesaw Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivialLocusRigidifiedBundleClosedSeesawStatement.lean

import Mathlib
import Definitions.hex_4a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialLocusRigidifiedBundleClosedSeesaw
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


