-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.K.traceKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:34:09.586516+00:00
-- url     : https://prove2.me/submissions/47ec2426-0ee7-4fab-9d75-e81ae085c07d

import Definitions.hex_2c.hex_0c.Def_GroundTheory_AutomorphicForms_TraceClass
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_5c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TraceKer
import Theorems.hex_ee.hex_f5.Thm_Formalism_MainNotions_LeviCoordinates_rrd_countable
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_f2.hex_d7.Thm_GroundTheory_Automorphic_ennreal_mul_le_sq_add_sq
import Theorems.hex_4b.hex_54.Thm_GroundTheory_Automorphic_enorm_inner_comm
import Theorems.hex_4c.hex_e5.Thm_GroundTheory_Automorphic_enorm_sq_eq_tsum
import Theorems.hex_bf.hex_38.Thm_GroundTheory_Automorphic_hasSum_inner_comp_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory GroundTheory.Automorphic
open scoped InnerProductSpace
private theorem lintegral_sq_ne_top {X H : Type} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup H] {u : X → H} (hu : MemLp u 2 ν) : ∫⁻ x, ‖u x‖ₑ ^ 2 ∂ν ≠ ⊤ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hu.2
  simpa using h.ne
private theorem parseval_integral {X H ι : Type} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι ℂ H) {u v : X → H} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ∑' i, ∫ x, ⟪u x, b i⟫_ℂ * ⟪b i, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, v x⟫_ℂ ∂ν := by
  have hm : ∀ i, AEStronglyMeasurable (fun x => ⟪u x, b i⟫_ℂ * ⟪b i, v x⟫_ℂ) ν := fun i =>
    (hu.1.inner aestronglyMeasurable_const).mul (aestronglyMeasurable_const.inner hv.1)
  rw [← integral_tsum hm]
  · simp only [b.tsum_inner_mul_inner]
  · rw [← lintegral_tsum fun i => (hm i).enorm]
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (‖u x‖ₑ ^ 2 + ‖v x‖ₑ ^ 2) ∂ν) ?_ (lintegral_mono fun x => ?_)
    · rw [lintegral_add_left' (hu.1.enorm.pow_const 2)]
      exact ENNReal.add_ne_top.2 ⟨lintegral_sq_ne_top hu, lintegral_sq_ne_top hv⟩
    · rw [enorm_sq_eq_tsum b (u x), enorm_sq_eq_tsum b (v x), ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [enorm_mul, enorm_inner_comm (u x)]
      exact ennreal_mul_le_sq_add_sq _ _
end

set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.K
theorem _root_.solution :
    ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
      (A M B : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (k₁ k₂ : X → Lp ℂ 2 ν), MemLp k₁ 2 ν → MemLp k₂ 2 ν →
      IsHilbertSchmidt A → IsHilbertSchmidt B →
      (∀ φ, (A φ : X → ℂ) =ᵐ[ν] fun x => ⟪k₁ x, φ⟫_ℂ) →
      (∀ φ, (ContinuousLinearMap.adjoint B φ : X → ℂ) =ᵐ[ν] fun x => ⟪k₂ x, φ⟫_ℂ) →
      trace (A ∘L M ∘L B) = ∫ x, ⟪k₁ x, M (k₂ x)⟫_ℂ ∂ν := by
  intro X _ ν _ _ A M B k₁ k₂ h₁ h₂ hA hB eA eB
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  have : Countable w := Formalism.MainNotions.LeviCoordinates.rrd_countable b.orthonormal
  have hMB : IsHilbertSchmidt (M ∘L B) := hB.comp_left M
  have h0 : trace (A ∘L M ∘L B) = ∑' i, ⟪b i, (M ∘L B) (A (b i))⟫_ℂ :=
    (hasSum_inner_comp_comm (stdHilbertBasis ℂ (Lp ℂ 2 ν)) b hA hMB).tsum_eq
  rw [h0, ← parseval_integral b (v := fun x => M (k₂ x)) h₁ (M.comp_memLp' h₂)]
  refine tsum_congr fun i => ?_
  rw [ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left M, ← ContinuousLinearMap.adjoint_inner_left B,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [eA (b i), eB (ContinuousLinearMap.adjoint M (b i))] with x hx hy
  rw [hx, hy, RCLike.inner_apply, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]
end UpperTheory.ConvolutionTheory.K
