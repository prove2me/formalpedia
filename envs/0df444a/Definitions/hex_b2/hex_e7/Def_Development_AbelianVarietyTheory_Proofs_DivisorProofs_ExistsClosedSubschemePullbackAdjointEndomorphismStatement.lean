-- Prove2me | Definitions.hex_b2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemePullbackAdjointEndomorphismStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemePullbackAdjointEndomorphismStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:14:17.275623+00:00
-- url     : https://prove2.me/theorems/b2e77124-ffef-55ed-b894-6b30b0c89851
-- title:
--   Exists Closed Subscheme Pullback Adjoint Endomorphism Statement
-- statement:
--   Definitions and structural lemmas for Exists Closed Subscheme Pullback Adjoint Endomorphism Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemePullbackAdjointEndomorphismStatement.lean

import Mathlib
import Definitions.hex_b6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemePullbackAdjointEndomorphism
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


