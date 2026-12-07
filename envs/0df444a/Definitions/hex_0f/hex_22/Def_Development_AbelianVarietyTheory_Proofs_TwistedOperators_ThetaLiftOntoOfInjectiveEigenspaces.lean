-- Prove2me | Definitions.hex_0f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftOntoOfInjectiveEigenspaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftOntoOfInjectiveEigenspaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:33:47.383908+00:00
-- url     : https://prove2.me/theorems/0f22fa0d-8533-587e-9a6c-57f1dd640aa1
-- title:
--   Theta Lift Onto Of Injective Eigenspaces
-- statement:
--   Definitions and structural lemmas for Theta Lift Onto Of Injective Eigenspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftOntoOfInjectiveEigenspaces.lean

import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth
import Definitions.hex_7b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodFormsLeRangeThetaAdjointBaseTupleStatement
import Definitions.hex_86.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KernelProjectionPreservesGoodFormsBaseLevelStatement
import Definitions.hex_a8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftInjectiveGoodPartJointEigenspaceStatement
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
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
namespace GlobalTheory.LiftOntoRed
end GlobalTheory.LiftOntoRed


