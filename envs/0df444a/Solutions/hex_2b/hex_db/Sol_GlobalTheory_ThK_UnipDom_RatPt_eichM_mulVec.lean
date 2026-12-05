-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatPt.eichM_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:34.809305+00:00
-- url     : https://prove2.me/submissions/fe16b91a-8c24-4a0d-8aff-bb6cbc790cb8

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Theorems.hex_49.hex_5f.Thm_P2M_GlobalTheory_ThK_UnipDom_RatPt_smul_mulVec__869bb6452030
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem solution (x w v : Fin n → E) : eichM σ J x w *ᵥ v = eich σ J x w v := by
  ext i
  simp only [eichM, eich, Matrix.add_mulVec, Matrix.one_mulVec, smul_mulVec', Matrix.vecMulVec_mulVec,
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [dotProduct_comm _ v, dotProduct_comm _ v]
  ring
