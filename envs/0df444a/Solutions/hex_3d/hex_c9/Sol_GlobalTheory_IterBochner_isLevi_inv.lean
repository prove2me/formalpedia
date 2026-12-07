-- Prove2me | solution 1 for GlobalTheory.IterBochner.isLevi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:22.762685+00:00
-- url     : https://prove2.me/submissions/d91ac620-ab09-4e1d-adc8-187d0013fe93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_38.hex_d4.Thm_P2M_GlobalTheory_IterBochner_mat_inv_mul__ae57995cd4d5
import Theorems.hex_16.hex_bb.Thm_P2M_GlobalTheory_IterBochner_mat_mul_inv__3aa1d571ba8b
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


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
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IterBochner
theorem _root_.solution {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} (H : Plane E n n₁) (t : (AE F E)ˣ) (h₁ : UA σ W₁.J)
    (h : UA σ W.J) (hl : IsLevi H t h₁ h) : IsLevi H t⁻¹ h₁⁻¹ h⁻¹ := by
  obtain ⟨hx, hy, hι⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · have e : incV F H.x = mat h⁻¹ *ᵥ ((t : AE F E) • incV F H.x) := by
      rw [← hx, Matrix.mulVec_mulVec, mat_inv_mul', Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at e
    calc mat h⁻¹ *ᵥ incV F H.x = ((t⁻¹ : (AE F E)ˣ) : AE F E) • ((t : AE F E) • mat h⁻¹ *ᵥ incV F H.x) := by
          rw [smul_smul, Units.inv_mul, one_smul]
      _ = _ := by rw [← e]
  · have e : incV F H.y = mat h⁻¹ *ᵥ (cA σ ((t⁻¹ : (AE F E)ˣ) : AE F E) • incV F H.y) := by
      rw [← hy, Matrix.mulVec_mulVec, mat_inv_mul', Matrix.one_mulVec]
    rw [Matrix.mulVec_smul] at e
    rw [inv_inv]
    calc mat h⁻¹ *ᵥ incV F H.y = cA σ (t : AE F E) • (cA σ ((t⁻¹ : (AE F E)ˣ) : AE F E) • mat h⁻¹ *ᵥ incV F H.y) := by
          rw [smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul]
      _ = _ := by rw [← e]
  · calc mat h⁻¹ * incM F H.ι = mat h⁻¹ * (incM F H.ι * mat h₁) * mat h₁⁻¹ := by
          rw [Matrix.mul_assoc (mat h⁻¹), Matrix.mul_assoc (incM F H.ι), mat_mul_inv', Matrix.mul_one]
      _ = mat h⁻¹ * (mat h * incM F H.ι) * mat h₁⁻¹ := by rw [hι]
      _ = incM F H.ι * mat h₁⁻¹ := by rw [← Matrix.mul_assoc, mat_inv_mul', Matrix.one_mul]
end GlobalTheory.IterBochner
