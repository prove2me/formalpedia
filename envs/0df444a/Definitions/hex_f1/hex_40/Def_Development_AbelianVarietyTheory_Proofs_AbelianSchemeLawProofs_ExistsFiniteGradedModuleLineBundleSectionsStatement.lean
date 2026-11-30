-- Prove2me | Definitions.hex_f1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsFiniteGradedModuleLineBundleSectionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsFiniteGradedModuleLineBundleSectionsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:57.508584+00:00
-- url     : https://prove2.me/theorems/f1406cc7-af02-44cd-a8c1-cded90c23569
-- title:
--   Exists Finite Graded Module Line Bundle Sections Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Graded Module Line Bundle Sections Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsFiniteGradedModuleLineBundleSectionsStatement.lean

import Mathlib
import Definitions.hex_7f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsFiniteGradedModuleLineBundleSections
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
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


