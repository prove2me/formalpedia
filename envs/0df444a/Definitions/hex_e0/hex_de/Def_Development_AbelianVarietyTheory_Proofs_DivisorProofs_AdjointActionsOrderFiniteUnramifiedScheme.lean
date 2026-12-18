-- Prove2me | Definitions.hex_e0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointActionsOrderFiniteUnramifiedScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointActionsOrderFiniteUnramifiedScheme
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:30:57.283893+00:00
-- url     : https://prove2.me/theorems/e0de4bd7-3cec-5018-a603-aab9243cb382
-- title:
--   Adjoint Actions Order Finite Unramified Scheme
-- statement:
--   Definitions and structural lemmas for Adjoint Actions Order Finite Unramified Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointActionsOrderFiniteUnramifiedScheme.lean

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSchemeAdjointActionsAbelianStatement
import Definitions.hex_8c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionSchemeStatement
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


