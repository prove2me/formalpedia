-- Prove2me | Definitions.hex_02.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismUniformisedGroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismUniformisedGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:08.59997+00:00
-- url     : https://prove2.me/theorems/024ff33a-5af4-5300-9c25-5d5a442c6b1e
-- title:
--   Exists Adjoint Endomorphism Uniformised Group
-- statement:
--   Definitions and structural lemmas for Exists Adjoint Endomorphism Uniformised Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjointEndomorphismUniformisedGroup.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericNormalLocalBaseStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianExtensionOverNormalBase
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointEndomorphismsCubeLBOfDenseFibres
import Definitions.hex_61.hex_ab.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_TrivLocusFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.GroupAdjoint
open GlobalTheory.CechPic GlobalTheory.AbDual
end GlobalTheory.Mum.GroupAdjoint


