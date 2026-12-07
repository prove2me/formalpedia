-- Prove2me | solution 1 for GlobalTheory.DiagThetaRatF.det_ne_zero_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:42.946845+00:00
-- url     : https://prove2.me/submissions/4fb5f640-71cc-437e-84e7-2855c9b5836f

import Mathlib
import Definitions.hex_11.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMDblR
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
import Definitions.hex_c1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatricesDiscreteCocompactAdelicMatrixSpa
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_b5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralCompAut
import Theorems.hex_12.hex_f2.Thm_GlobalTheory_DiagThetaRatF_inclR_injective
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
open GlobalTheory GlobalTheory.DiagThetaRatF
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.DiagThetaRatF
theorem _root_.solution {n : ℕ} (g : GL (Fin n) (AF F ⊗[F] E)) (g₀ : Matrix (Fin n) (Fin n) E)
    (h : g.1 = incM F g₀) : g₀.det ≠ 0 := fun h0 => by
  haveI : Nontrivial (AF F ⊗[F] E) := (inclR_injective (F := F) (E := E)).nontrivial
  have := (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply, h] at this
  refine this ?_
  have e : (incM F g₀).det = inclR (F := F) (AF F) g₀.det := by
    rw [RingHom.map_det]; rfl
  rw [e, h0, map_zero]
end GlobalTheory.DiagThetaRatF
