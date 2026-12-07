-- Prove2me | Definitions.hex_64.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftInjectiveGoodPartJointEigenspace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftInjectiveGoodPartJointEigenspace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:36:16.324534+00:00
-- url     : https://prove2.me/theorems/645e62dd-0573-5336-b35d-89f05c9f9085
-- title:
--   Theta Lift Injective Good Part Joint Eigenspace
-- statement:
--   Definitions and structural lemmas for Theta Lift Injective Good Part Joint Eigenspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftInjectiveGoodPartJointEigenspace.lean

import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Definitions.hex_4c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointApplyOfEigen
import Definitions.hex_92.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjIdealEqOfConjPl
import Definitions.hex_01.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodVOfGoodL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
set_option maxHeartbeats 1000000
namespace GlobalTheory.InjEigen
end GlobalTheory.InjEigen


