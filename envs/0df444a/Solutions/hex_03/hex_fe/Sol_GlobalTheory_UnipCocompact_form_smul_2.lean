-- Prove2me | solution 2 for GlobalTheory.UnipCocompact.form_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:36.234957+00:00
-- url     : https://prove2.me/submissions/419ddde0-46ad-4b7f-9b86-627e6db77a4a

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmetic
import Theorems.hex_5b.hex_ac.Thm_GlobalTheory_LatVac_RatDual_form_smul
import Theorems.hex_e7.hex_87.Thm_GlobalTheory_LeviCont_form_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x v : Fin n → E) (s : E) :
    form σ J x (s • v) = σ s * form σ J x v := by
  first
  | exact (GlobalTheory.LeviCont.form_smul_right σ J s x v)
  | (intros; exact (GlobalTheory.LeviCont.form_smul_right σ J s x v))
  | (apply GlobalTheory.LeviCont.form_smul_right <;> first | assumption | infer_instance)
