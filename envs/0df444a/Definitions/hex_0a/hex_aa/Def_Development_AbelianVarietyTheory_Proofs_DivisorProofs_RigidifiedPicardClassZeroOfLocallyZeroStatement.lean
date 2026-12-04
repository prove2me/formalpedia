-- Prove2me | Definitions.hex_0a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPicardClassZeroOfLocallyZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPicardClassZeroOfLocallyZeroStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:48:20.765154+00:00
-- url     : https://prove2.me/theorems/0aaa2427-0c8c-552b-aedf-28a2ce5ec576
-- title:
--   Rigidified Picard Class Zero Of Locally Zero Statement
-- statement:
--   Definitions and structural lemmas for Rigidified Picard Class Zero Of Locally Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedPicardClassZeroOfLocallyZeroStatement.lean

import Mathlib
import Definitions.hex_87.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedPicardClassZeroOfLocallyZero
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


