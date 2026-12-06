-- Prove2me | solution 1 for GlobalTheory.SplitDict.pairing_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:47:34.88665+00:00
-- url     : https://prove2.me/submissions/21296727-e6ba-460f-8e92-9e1660acfaf3

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicLatticeAtFinitePlaceIffInert
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_60.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalDictionarySplitPlace
import Theorems.hex_8a.hex_be.Thm_GlobalTheory_SplitDict_form_mem
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_SplitDict_splitLat_induction
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitDict
open GlobalTheory.InertLocField GlobalTheory.InertSelfDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} {B : Base F E} (hB : B.IsGood σ) {d r s : ℕ} {W : Spc F E d}
    (hW : W.IsSkew σ B r s) {v : Pl F} (hu : PsiUnr B.ψ v) (τ : E →ₐ[F] Fv F v) {u₁ u₂ : Fin d → Fv F v}
    (h₁ : u₁ ∈ splitLat τ W.L) (h₂ : u₂ ∈ splitLat (τ.comp σ) W.L) :
    u₁ ⬝ᵥ W.J.map τ *ᵥ u₂ ∈ v.adicCompletionIntegers F := by
  let O : Submodule (v.adicCompletionIntegers F) (Fv F v) :=
    { carrier := v.adicCompletionIntegers F
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun c _ hx => mul_mem c.2 hx }
  let β : (Fin d → Fv F v) →ₗ[Fv F v] (Fin d → Fv F v) →ₗ[Fv F v] Fv F v := Matrix.toLinearMap₂' (Fv F v) (W.J.map τ)
  have hβ : ∀ a b, β a b = a ⬝ᵥ W.J.map τ *ᵥ b := fun a b => Matrix.toLinearMap₂'_apply' _ a b
  rw [← hβ]
  refine splitLat_induction (O.comap ((β.flip u₂).restrictScalars _)) (fun x hx => ?_) h₁
  refine splitLat_induction (O.comap ((β fun i => τ (x i)).restrictScalars _)) (fun y hy => ?_) h₂
  show β _ _ ∈ v.adicCompletionIntegers F
  rw [hβ]
  convert form_mem hB hW hu τ hx hy using 1
  simp [form, dotProduct, Matrix.mulVec, map_sum]
