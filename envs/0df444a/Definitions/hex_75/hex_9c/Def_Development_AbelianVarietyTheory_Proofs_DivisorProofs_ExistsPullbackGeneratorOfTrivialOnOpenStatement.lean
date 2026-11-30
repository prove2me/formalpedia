-- Prove2me | Definitions.hex_75.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGeneratorOfTrivialOnOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGeneratorOfTrivialOnOpenStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:55:01.056203+00:00
-- url     : https://prove2.me/theorems/759c4556-eb5d-5af7-8f6b-d1652b63c018
-- title:
--   Exists Pullback Generator Of Trivial On Open Statement
-- statement:
--   Definitions and structural lemmas for Exists Pullback Generator Of Trivial On Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPullbackGeneratorOfTrivialOnOpenStatement.lean

import Mathlib
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackGeneratorOfTrivialOnOpen
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


