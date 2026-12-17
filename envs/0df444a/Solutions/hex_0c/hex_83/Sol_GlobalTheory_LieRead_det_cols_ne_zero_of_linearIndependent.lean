-- Prove2me | solution 1 for GlobalTheory.LieRead.det_cols_ne_zero_of_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:13:58.230044+00:00
-- url     : https://prove2.me/submissions/a7f94100-614b-404a-a887-135c506df8bd

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_07.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticeContainsScaledBasisStatement
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSumStatement
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDetStatement
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullLatticePrimeToPBasisStatement
import Definitions.hex_11.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompareStatement
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
import Definitions.hex_ad.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatLogEqLogStatement
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDegreeAdelicSum
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieRead
namespace GlobalTheory.LieRead
theorem _root_.solution {K : Type} [Field K] {g : ℕ} (x : Fin g → Fin g → K) (hx : LinearIndependent K x) :
    (Matrix.of fun i k => x k i).det ≠ 0 := by
  have h1 : IsUnit (Matrix.of x) := (Matrix.linearIndependent_rows_iff_isUnit).mp hx
  have h2 : (Matrix.of fun i k => x k i) = (Matrix.of x).transpose := rfl
  rw [h2, Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h1).ne_zero
end GlobalTheory.LieRead
