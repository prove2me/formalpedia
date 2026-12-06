-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.globalZeta_eq_euler
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:57:37.176477+00:00
-- url     : https://prove2.me/submissions/6fc87fb9-afb2-4eb4-bbd1-c5b31ee803eb

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_fd.hex_70.Thm_GroundTheory_Automorphic_GJStandardL_continuous_archIntegrand
import Theorems.hex_aa.hex_38.Thm_GroundTheory_Automorphic_GJStandardL_continuous_finIntegrand
import Theorems.hex_87.hex_bf.Thm_GroundTheory_Automorphic_GJStandardL_finConst_pos
import Theorems.hex_ad.hex_b8.Thm_GroundTheory_Automorphic_GJStandardL_hasProd_finite
import Theorems.hex_ef.hex_d7.Thm_GroundTheory_Automorphic_GJStandardL_integral_eq_mul
import Theorems.hex_56.hex_d7.Thm_GroundTheory_Automorphic_GJStandardL_lintegral_eq_mul
import Theorems.hex_dd.hex_92.Thm_GroundTheory_Automorphic_GJStandardL_localIntegrand_eq_one
import Theorems.hex_50.hex_96.Thm_GroundTheory_Automorphic_GJStandardL_prodConst_pos
import Theorems.hex_83.hex_71.Thm_GroundTheory_Automorphic_GJStandardL_zetaIntegrand_eq
import Theorems.hex_41.hex_e4.Thm_P2M_GroundTheory_Automorphic_GJStandardL_continuous_localIntegrand__9c6adf58110c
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
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {V : HeightOneSpectrum (𝓞 K) → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {S : Finset (HeightOneSpectrum (𝓞 K))}
  {Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ}
  {π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)} {ξ : ∀ v, V v}
  {ℓ : ∀ v, Module.Dual ℂ (V v)}
theorem solution (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]
    (μi : Measure (AdelicGLn.InfiniteAdelicGL K n)) [μi.IsHaarMeasure]
    (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ))
    (hSB : ∀ v ∈ S, IsSchwartzBruhat (Φ v))
    (hS0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n)
    (hξ : ∀ v, ξ v ∈ smoothVectors (π v))
    (hsph : ∀ v ∉ S, ξ v ∈ fixedVectors (π v) (integralGL (v.adicCompletion K) n) ∧ ℓ v (ξ v) = 1)
    {f : AdelicGLn.AdelicGL K n → ℂ} {fi : AdelicGLn.InfiniteAdelicGL K n → ℂ} (hfi : Continuous fi)
    (hf : ∀ g, f g = fi (archComp K n g) *
      ∏ᶠ v, Parabolic.matrixCoeff (π v) (ξ v) (ℓ v) (localComp n v g))
    {s : ℂ} (hint : Integrable (GJGlobal.zetaIntegrand (matrixTensor φ Φ) f s) ν) :
    GJGlobal.globalZeta ν (matrixTensor φ Φ) f s =
        (((prodConst ν μi : ℝ) * finConst K n : ℝ) : ℂ) * archZeta μi φ fi s *
          ∏' v, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s ∧
      (¬ (archIntegrand φ fi s =ᵐ[μi] 0) →
        Integrable (finIntegrand Φ π ξ ℓ s) Measure.haar ∧
        HasProd (fun v ↦ zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s)
          (∏' v, zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s)) := by
  set A := archIntegrand φ fi s with hAdef
  set B := finIntegrand Φ π ξ ℓ s with hBdef
  have hA : Continuous A := continuous_archIntegrand φ hfi s
  have hB : Continuous B := continuous_finIntegrand hSB hS0 hsph hξ s
  have hH : GJGlobal.zetaIntegrand (matrixTensor φ Φ) f s =
      fun g ↦ A (archComp K n g) * B (finComp K n g) := funext (zetaIntegrand_eq φ hS0 hsph hf s)
  have hZ : GJGlobal.globalZeta ν (matrixTensor φ Φ) f s =
      ((prodConst ν μi : ℝ) : ℂ) * ((∫ x, A x ∂μi) * ∫ y, B y ∂Measure.haar) := by
    rw [GJGlobal.globalZeta, hH]
    exact integral_eq_mul ν μi A B
  have hzA : archZeta μi φ fi s = ∫ x, A x ∂μi := rfl
  by_cases h0 : A =ᵐ[μi] 0
  · have hA0 : ∫ x, A x ∂μi = 0 := by
      rw [integral_congr_ae h0]
      simp
    refine ⟨?_, fun h ↦ absurd h0 h⟩
    rw [hZ, hzA, hA0]
    simp
  · have hBint : Integrable B Measure.haar := by
      have hl := lintegral_eq_mul ν μi hA.measurable hB.measurable
      have hfin : ∫⁻ g, ‖A (archComp K n g) * B (finComp K n g)‖ₑ ∂ν < ⊤ := by
        have := hint.2
        rwa [hH] at this
      rw [hl] at hfin
      have hAne : ∫⁻ x, ‖A x‖ₑ ∂μi ≠ 0 := by
        intro h
        apply h0
        rw [lintegral_eq_zero_iff hA.measurable.enorm] at h
        filter_upwards [h] with x hx
        simpa using hx
      have hc0 : (prodConst ν μi : ℝ≥0∞) ≠ 0 := by exact_mod_cast (prodConst_pos ν μi).ne'
      refine ⟨hB.aestronglyMeasurable, ?_⟩
      have h1 := ENNReal.lt_top_of_mul_ne_top_right hfin.ne hc0
      exact ENNReal.lt_top_of_mul_ne_top_right h1.ne hAne
    have hP := hasProd_finite (fun v ↦ localIntegrand Φ π ξ ℓ s v)
      (fun v ↦ (continuous_localIntegrand' hSB hS0 hξ s v).measurable)
      (by
        filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv k hk
        exact localIntegrand_eq_one hS0 hsph s hv hk)
      (fun y ↦ rfl) hBint
    have hval := hP.tprod_eq
    refine ⟨?_, fun _ ↦ ⟨hBint, hP.multipliable.hasProd⟩⟩
    have hzv : (fun v ↦ zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (π v) (ξ v) (ℓ v)) s) =
        fun v ↦ ∫ h, localIntegrand Φ π ξ ℓ s v h ∂localHaar n v := rfl
    rw [hZ, hzA, hzv, hval]
    have hf0 : (finConst K n : ℂ) ≠ 0 := by exact_mod_cast (finConst_pos (K := K) (n := n)).ne'
    push_cast
    field_simp
    rfl
