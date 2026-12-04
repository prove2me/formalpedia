-- Prove2me | Definitions.hex_8e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOneStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:48:15.450769+00:00
-- url     : https://prove2.me/theorems/8ebd62bc-259e-59f3-a23e-d950b7da42e2
-- title:
--   Finrank Principal Polarisation Section Module Le One Statement
-- statement:
--   Definitions and structural lemmas for Finrank Principal Polarisation Section Module Le One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankPrincipalPolarisationSectionModuleLeOneStatement.lean

import Mathlib
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOne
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw


