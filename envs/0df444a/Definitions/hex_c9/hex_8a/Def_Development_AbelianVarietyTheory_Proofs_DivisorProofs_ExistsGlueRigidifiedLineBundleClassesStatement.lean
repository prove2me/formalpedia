-- Prove2me | Definitions.hex_c9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueRigidifiedLineBundleClassesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueRigidifiedLineBundleClassesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:55.086663+00:00
-- url     : https://prove2.me/theorems/c98a315c-53dc-5e47-9543-07fe72acb716
-- title:
--   Exists Glue Rigidified Line Bundle Classes Statement
-- statement:
--   Definitions and structural lemmas for Exists Glue Rigidified Line Bundle Classes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlueRigidifiedLineBundleClassesStatement.lean

import Mathlib
import Definitions.hex_54.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueRigidifiedLineBundleClasses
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


