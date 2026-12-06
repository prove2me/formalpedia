-- Prove2me | Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftExists
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T21:02:44.636122+00:00
-- url     : https://prove2.me/theorems/0827dc67-beb7-50d2-9e5d-1c94d0edadea
-- title:
--   Central Shift Exists
-- statement:
--   Definitions and structural lemmas for Central Shift Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralShiftExists.lean

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_7c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InjectiveOfIndep
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CentralShift
section Generic
variable {A : Type} [CommRing A] {n : ℕ}
def scal (n : ℕ) {u v : A} (h : u * v = 1) : GL (Fin n) A where
  val := u • (1 : Matrix (Fin n) (Fin n) A)
  inv := v • (1 : Matrix (Fin n) (Fin n) A)
  val_inv := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, one_smul, one_mul]
  inv_val := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm v, h, one_smul, one_mul]
end Generic
section Frame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Frame
section Adelic
open GlobalTheory.LevSplit
variable {D : D7}
end Adelic
end GlobalTheory.CentralShift
end


