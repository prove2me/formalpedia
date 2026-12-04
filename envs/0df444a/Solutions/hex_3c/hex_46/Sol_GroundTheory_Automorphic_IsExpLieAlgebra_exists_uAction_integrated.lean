-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.exists_uAction_integrated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:08.52139+00:00
-- url     : https://prove2.me/submissions/a4359df4-740b-4640-adcf-ab3cbce6b52d

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Theorems.hex_0b.hex_b5.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_const_mul
import Theorems.hex_c7.hex_e0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_add
import Theorems.hex_59.hex_7c.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_rightDeriv_integral_mul
import Theorems.hex_b7.hex_fe.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integral_mul_add
import Theorems.hex_26.hex_7b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integral_mul_const_mul
import Theorems.hex_36.hex_fb.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrated_add_kernel
import Theorems.hex_23.hex_92.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrated_const_mul_kernel
import Theorems.hex_e7.hex_a9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivOp_integrated_convDeriv
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution (u : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra) {γ : G → ℂ}
    (hγ : h.IsTestFunction γ) :
    ∃ γ', h.IsTestFunction γ' ∧
      (∀ w : E, (h.uAction π u ⟨π.integrated μ γ w, h.isSmoothVector_integrated π μ hγ w⟩ : E) =
        π.integrated μ γ' w) ∧
      ∀ (Ψ : G → ℂ) (hΨ : Continuous Ψ),
        (h.rightUAction (F := ℂ) u
            ⟨fun g => ∫ y, Ψ (g * y) * γ y ∂μ, h.isSmoothFun_integral_mul μ hΨ hγ⟩ : G → ℂ) =
          fun g => ∫ y, Ψ (g * y) * γ' y ∂μ := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℝ h.lieSubalgebra t = u :=
    RingCon.mkₐ_surjective (α := ℝ) (UniversalEnvelopingAlgebra.ringCon ℝ h.lieSubalgebra) u
  induction t using TensorAlgebra.induction generalizing γ with
  | algebraMap r =>
    refine ⟨fun y => (r : ℂ) * γ y, hγ.const_mul _, fun w => ?_, fun Ψ hΨ => ?_⟩
    · rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, integrated_const_mul_kernel]
      show r • π.integrated μ γ w = (r : ℂ) • π.integrated μ γ w
      exact (Complex.coe_smul r _).symm
    · rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      funext g
      show r • (∫ y, Ψ (g * y) * γ y ∂μ) = ∫ y, Ψ (g * y) * ((r : ℂ) * γ y) ∂μ
      rw [integral_mul_const_mul, Complex.real_smul]
  | ι x =>
    refine ⟨h.convDeriv (h.ofLie x) γ, hγ.convDeriv _, fun w => ?_, fun Ψ hΨ => ?_⟩
    · show (h.uAction π (UniversalEnvelopingAlgebra.ι ℝ x)
        ⟨π.integrated μ γ w, h.isSmoothVector_integrated π μ hγ w⟩ : E) = _
      rw [uAction_ι, coe_derivEnd, h.derivOp_integrated_convDeriv μ π hγ]
    · show (h.rightUAction (F := ℂ) (UniversalEnvelopingAlgebra.ι ℝ x)
        ⟨fun g => ∫ y, Ψ (g * y) * γ y ∂μ, h.isSmoothFun_integral_mul μ hΨ hγ⟩ : G → ℂ) = _
      rw [rightUAction_ι, coe_rightDerivEnd]
      funext g
      exact h.rightDeriv_integral_mul μ hΨ hγ _ g
  | mul a b ha hb =>
    obtain ⟨γb, hγb, hb1, hb2⟩ := hb hγ
    obtain ⟨γab, hγab, ha1, ha2⟩ := ha hγb
    refine ⟨γab, hγab, fun w => ?_, fun Ψ hΨ => ?_⟩
    · rw [map_mul, map_mul, Module.End.mul_apply]
      have e : h.uAction π (UniversalEnvelopingAlgebra.mkAlgHom ℝ h.lieSubalgebra b)
          ⟨π.integrated μ γ w, h.isSmoothVector_integrated π μ hγ w⟩ =
          ⟨π.integrated μ γb w, h.isSmoothVector_integrated π μ hγb w⟩ := Subtype.ext (hb1 w)
      rw [e]
      exact ha1 w
    · rw [map_mul, map_mul, Module.End.mul_apply]
      have e : h.rightUAction (F := ℂ) (UniversalEnvelopingAlgebra.mkAlgHom ℝ h.lieSubalgebra b)
          ⟨fun g => ∫ y, Ψ (g * y) * γ y ∂μ, h.isSmoothFun_integral_mul μ hΨ hγ⟩ =
          ⟨fun g => ∫ y, Ψ (g * y) * γb y ∂μ, h.isSmoothFun_integral_mul μ hΨ hγb⟩ :=
        Subtype.ext (hb2 Ψ hΨ)
      rw [e]
      exact ha2 Ψ hΨ
  | add a b ha hb =>
    obtain ⟨γa, hγa, ha1, ha2⟩ := ha hγ
    obtain ⟨γb, hγb, hb1, hb2⟩ := hb hγ
    refine ⟨fun y => γa y + γb y, hγa.add hγb, fun w => ?_, fun Ψ hΨ => ?_⟩
    · rw [map_add, map_add, LinearMap.add_apply, Submodule.coe_add, ha1 w, hb1 w,
        integrated_add_kernel h μ π hγa hγb]
    · rw [map_add, map_add, LinearMap.add_apply, Submodule.coe_add, ha2 Ψ hΨ, hb2 Ψ hΨ]
      funext g
      exact (h.integral_mul_add μ hΨ hγa hγb g).symm
end GroundTheory.Automorphic.IsExpLieAlgebra
