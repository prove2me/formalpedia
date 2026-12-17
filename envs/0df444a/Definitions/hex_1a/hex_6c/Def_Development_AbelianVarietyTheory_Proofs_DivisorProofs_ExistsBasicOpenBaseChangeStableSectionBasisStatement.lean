-- Prove2me | Definitions.hex_1a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenBaseChangeStableSectionBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenBaseChangeStableSectionBasisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:57:04.398716+00:00
-- url     : https://prove2.me/theorems/1a6c402e-b03a-5e63-8031-e37a7ed1753b
-- title:
--   Exists Basic Open Base Change Stable Section Basis Statement
-- statement:
--   Definitions and structural lemmas for Exists Basic Open Base Change Stable Section Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenBaseChangeStableSectionBasisStatement.lean

import Mathlib
import Definitions.hex_6c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenBaseChangeStableSectionBasis
import Mathlib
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
open ReciprocityTheory.ChartRestriction.G.Out


