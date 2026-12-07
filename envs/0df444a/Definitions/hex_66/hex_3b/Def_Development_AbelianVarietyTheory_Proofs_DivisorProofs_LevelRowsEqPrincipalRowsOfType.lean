-- Prove2me | Definitions.hex_66.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsEqPrincipalRowsOfType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsEqPrincipalRowsOfType
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:48:43.36937+00:00
-- url     : https://prove2.me/theorems/663bb3c7-c7a3-5e11-a830-7edf51f3b7c5
-- title:
--   Level Rows Eq Principal Rows Of Type
-- statement:
--   Definitions and structural lemmas for Level Rows Eq Principal Rows Of Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelRowsEqPrincipalRowsOfType.lean

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelRowsEqTypeVectorsOfLevel
import Definitions.hex_ab.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointLiftRangeLeGoodBlockEigenspacesStatement
import Definitions.hex_3a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftCarryingOfBaseTupleRowsStatement
import Definitions.hex_04.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelRowsEqTopStatement
import Definitions.hex_f6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupRowsEigenpartsPrincipalLevelEqTopStatement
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
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram)
noncomputable section
namespace GlobalTheory.LevelRowsPrincipal
end GlobalTheory.LevelRowsPrincipal


