-- Prove2me | solution 1 for GlobalTheory.OmTwist.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:41:00.043924+00:00
-- url     : https://prove2.me/submissions/a6cd92c4-f18c-4f19-ba19-d8f84ebbeeb1

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_b0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDet
import Theorems.hex_a8.hex_c6.Thm_GlobalTheory_OmTwist_omQuot_mul
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.OmTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.OmTwist
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r n : ℕ) (μ : kˣ →* ℂˣ) (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin r) k) V) (τ : Representation ℂ (GL (Fin n) k) W), OmQuot μ σ τ ↔ OmQuot 1 (twist σ (detChar (Fin r) μ⁻¹)) (twist τ (detChar (Fin n) μ)) := by
  intro k _ _ _ _ r n μ V W _ _ _ _ σ τ
  constructor
  · intro hq
    have := omQuot_mul μ μ⁻¹ σ τ hq
    rwa [mul_inv_cancel, inv_inv] at this
  · intro hq
    have := omQuot_mul 1 μ _ _ hq
    have e1 : detChar (Fin r) μ * detChar (Fin r) μ⁻¹ = (1 : GL (Fin r) k →* ℂˣ) := by
      ext g; simp
    have e2 : detChar (Fin n) μ⁻¹ * detChar (Fin n) μ = (1 : GL (Fin n) k →* ℂˣ) := by
      ext g; simp
    rwa [one_mul, twist_twist, twist_twist, e1, e2, twist_one, twist_one] at this
end GlobalTheory.OmTwist
