-- Prove2me | Definitions.hex_1e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftOfObstructionZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftOfObstructionZeroStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T12:21:00.422347+00:00
-- url     : https://prove2.me/theorems/1ee00a2b-2bcb-5d27-b5ae-cd216ef5333b
-- title:
--   Exists Line Bundle Lift Of Obstruction Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Lift Of Obstruction Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleLiftOfObstructionZeroStatement.lean

import Mathlib
import Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLiftOfObstructionZero
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory


