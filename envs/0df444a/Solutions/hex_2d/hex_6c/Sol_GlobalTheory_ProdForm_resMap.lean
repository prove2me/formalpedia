-- Prove2me | solution 1 for GlobalTheory.ProdForm.resMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:07.537801+00:00
-- url     : https://prove2.me/submissions/a2f54d47-ae88-422f-a950-a558e20887f7

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharFinprodLocKMulInfEqOneStatement
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMInfinityComponentGlobalUnitStatement
import Definitions.hex_e0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement
import Definitions.hex_ef.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMSplitPlaceMulConjPlaceEqOneStatement
import Definitions.hex_11.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfConjugatePlaceEqStatement
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOrEqOfUnderMaximalRealSubfieldEqCMFieldStatement
import Definitions.hex_5f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMLocKNonsplitEqNegOnePowStatement
import Definitions.hex_6f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjResultantOfEllPolysStatement
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfMulAndAbsHalfNegOneStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSectionStatement
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ProdForm
namespace GlobalTheory.ProdForm
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] (f : K →+* L) (P Q : K[X]),
    resultant (P.map f) (Q.map f) = f (resultant P Q) := by
  intro K L _ _ f P Q
  rw [Polynomial.natDegree_map, Polynomial.natDegree_map]
  exact Polynomial.resultant_map_map P Q _ _ f
end GlobalTheory.ProdForm
