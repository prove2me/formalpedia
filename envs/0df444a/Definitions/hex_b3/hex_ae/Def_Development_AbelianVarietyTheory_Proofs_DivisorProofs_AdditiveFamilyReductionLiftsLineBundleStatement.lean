-- Prove2me | Definitions.hex_b3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyReductionLiftsLineBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyReductionLiftsLineBundleStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T08:38:51.753823+00:00
-- url     : https://prove2.me/theorems/b3ae3840-17c6-5055-8a36-3f39004a35c7
-- title:
--   Additive Family Reduction Lifts Line Bundle Statement
-- statement:
--   Definitions and structural lemmas for Additive Family Reduction Lifts Line Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyReductionLiftsLineBundleStatement.lean

import Mathlib
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyReductionLiftsLineBundle
import Definitions.hex_47.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThickId
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Obs GlobalTheory.LBLift
attribute [local instance] Over.cartesianMonoidalCategory


