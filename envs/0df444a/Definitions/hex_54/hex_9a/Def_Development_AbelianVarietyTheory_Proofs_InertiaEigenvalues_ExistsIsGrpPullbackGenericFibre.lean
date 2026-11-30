-- Prove2me | Definitions.hex_54.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackGenericFibre
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackGenericFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:19.308988+00:00
-- url     : https://prove2.me/theorems/549a7846-ef71-5ead-9f94-3a9053b70b5f
-- title:
--   Exists Is Grp Pullback Generic Fibre
-- statement:
--   Definitions and structural lemmas for Exists Is Grp Pullback Generic Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsGrpPullbackGenericFibre.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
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
noncomputable section
open scoped CategoryTheory.Obj
namespace GlobalTheory.GenericFibreUnif
end GlobalTheory.GenericFibreUnif


