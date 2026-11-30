-- Prove2me | Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:16:58.958884+00:00
-- url     : https://prove2.me/theorems/6c1309e5-d1a1-4d26-be51-b09a8ab595f1
-- title:
--   Serre Vanishing H1 Twist
-- statement:
--   Definitions and structural lemmas for Serre Vanishing H1 Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/SerreVanishingH1Twist.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_f1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsFiniteGradedModuleLineBundleSectionsStatement
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_14.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FirstCohomologyVanishesOfExactSecCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.AbLaw
end GlobalTheory.AbLaw


