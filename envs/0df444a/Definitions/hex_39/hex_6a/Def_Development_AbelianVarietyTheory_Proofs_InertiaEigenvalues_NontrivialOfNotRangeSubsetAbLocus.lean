-- Prove2me | Definitions.hex_39.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialOfNotRangeSubsetAbLocus
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialOfNotRangeSubsetAbLocus
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:18.785482+00:00
-- url     : https://prove2.me/theorems/396a88a7-dae2-53a7-ae68-cff44f2d0bb6
-- title:
--   Nontrivial Of Not Range Subset Ab Locus
-- statement:
--   Definitions and structural lemmas for Nontrivial Of Not Range Subset Ab Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialOfNotRangeSubsetAbLocus.lean

import Mathlib
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfUnifOfSubsingleton
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
namespace GlobalTheory.BadReductionLattice
end GlobalTheory.BadReductionLattice


