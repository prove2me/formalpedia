-- Prove2me | solution 1 for GlobalTheory.UnipCTLevi.conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:13.015515+00:00
-- url     : https://prove2.me/submissions/c56daebe-c5ab-4291-9c4d-d288608d04f1

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_6d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLevi
import Theorems.hex_30.hex_25.Thm_GlobalTheory_UnipCT_unip_eq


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCTLevi
open GlobalTheory.UnipCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnipCTLevi
theorem _root_.solution {n n₁ : ℕ} (Y : Spc F E n) (H : Plane E n n₁) (m : UA σ Y.J)
    (A B : Matrix (Fin n₁) (Fin n₁) (AE F E)) (hAB : B * A = 1)
    (hx : mat m⁻¹ *ᵥ incV F H.x = incV F H.x) (hx' : mat m *ᵥ incV F H.x = incV F H.x)
    (hA : mat m * incM F H.ι = incM F H.ι * A) (hB : mat m⁻¹ * incM F H.ι = incM F H.ι * B)
    (u : UA σ Y.J) (hu : u ∈ unip σ Y H) : m⁻¹ * u * m ∈ unip σ Y H := by
  rw [unip_eq] at hu ⊢
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun z => ?_⟩
  · rw [mat_mul', mat_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx', h1, hx]
  · obtain ⟨a, ha⟩ := h2 (A *ᵥ z)
    refine ⟨a, ?_⟩
    have e1 : mat m *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA]
    have e2 : mat m⁻¹ *ᵥ (incM F H.ι *ᵥ (A *ᵥ z)) = incM F H.ι *ᵥ z := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB, Matrix.mul_assoc, hAB, Matrix.mul_one]
    rw [mat_mul', mat_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, ha, Matrix.mulVec_add,
      Matrix.mulVec_smul, hx, e2]
end GlobalTheory.UnipCTLevi
