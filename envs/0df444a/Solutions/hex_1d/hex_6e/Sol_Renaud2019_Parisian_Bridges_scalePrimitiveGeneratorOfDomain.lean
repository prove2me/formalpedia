-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.scalePrimitiveGeneratorOfDomain
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:10:58.48297+00:00
-- url     : https://prove2.me/submissions/be3a6cd1-c2ef-4026-b2d5-29d555ec974c

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_c4.hex_22.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJumpProduct
import Theorems.hex_9f.hex_30.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLaplaceAssembly
import Theorems.hex_35.hex_72.Thm_Noba2018_Periodic_Bridges_discountedGeneratorContinuousPositiveBand
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
import Theorems.hex_5f.hex_43.Thm_AvramDividend_Classical_bv_scale_weighted_deriv_transform_of_boundary
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

private theorem ofDomainUniqueness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) 
    (d : ℝ) (θ0 : ℝ) (hθ0 : 0 ≤ θ0)
    (hDom : ∀ θ > θ0, d < L.ψ θ) (V : ℝ → ℝ) (hV : IsScaleFunction L d V)
    (hC : ContinuousOn (discountedGenerator L d (Wbar V)) (Ioi 0))
    (hLap : ∀ θ > 0, d < L.ψ θ →
      IntegrableOn (fun x => Real.exp (-(θ*x))*discountedGenerator L d (Wbar V) x) (Ioi 0) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*discountedGenerator L d (Wbar V) x) =
          (L.ψ θ-d)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*Wbar V x)) :
    ∀ x > 0, discountedGenerator L d (Wbar V) x = 1 := by
  let R := discountedGenerator L d (Wbar V)
  refine continuousOn_Ioi_eq_of_laplace_eq_signed R (fun _ => 1) θ0 hC
    continuousOn_const ?_
  intro θ hθ
  have ht := hθ0.trans_lt hθ
  have hψ := hDom θ hθ
  obtain ⟨hvI,hvE⟩ := hV.2.2.2.2 θ ht.le hψ
  obtain ⟨hi,hE⟩ := positive_laplace_interval_primitive_real V θ ht hvI
  obtain ⟨hcI,hcE⟩ := positive_laplace_constant_reference θ ht
  obtain ⟨hRI,hRE⟩ := hLap θ ht hψ
  refine ⟨?_,?_,?_⟩
  · simpa only [R,neg_mul] using hRI
  · simpa only [neg_mul,mul_one] using hcI
  · simp only [R,neg_mul,mul_one]
    rw [hRE,hcE]
    change (L.ψ θ-d)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*(∫ y in (0 : ℝ)..x, V y)) = 1/θ
    rw [hE,hvE]
    field_simp [ht.ne',(sub_pos.mpr hψ).ne'] <;> ring

private theorem weightedJetsOfOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (d : ℝ) (A : ℝ → ℝ) (hA0 : 0 < L.σ → A 0 = 0) (hA : IsScaleFunction L d A)
    (hA1 : ∀ t > 0, HasDerivAt A (deriv A t) t)
    (hU1 : ∀ t > 0, deriv (Wbar A) t = A t)
    (θ : ℝ) (ht : 0 < θ) (hψ : d < L.ψ θ) :
    let U := Wbar A
    let E (x : ℝ) := Real.exp (-(θ*x))
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    IntegrableOn (fun x => E x*U x) (Ioi 0) ∧
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z ∧
    IntegrableOn (fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), E x*(L.σ^2/2*iteratedDeriv 2 U x)) = (L.σ^2/2)*θ^2*Z := by
  let U := Wbar A
  let E (x : ℝ) := Real.exp (-(θ*x))
  let Z := ∫ x in Ioi (0 : ℝ), E x*U x
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨hI,hE⟩ := hA.2.2.2.2 θ ht.le hψ
  obtain ⟨hUI,hUE⟩ := positive_laplace_interval_primitive_real A θ ht hI
  have hZ : Z = (L.ψ θ-d)⁻¹/θ := by
    change (∫ x in Ioi (0 : ℝ), E x*(∫ s in (0 : ℝ)..x, A s)) = _
    rw [hUE,hE]
  have hpos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have he1 : (fun x => E x*A x) =ᵐ[μ] fun x => E x*deriv U x :=
    hpos.mono fun x hx => by
      change E x * A x = E x * deriv (Wbar A) x
      rw [hU1 x hx]
  have h1I : IntegrableOn (fun x => E x*deriv U x) (Ioi 0) := hI.congr he1
  have h1E : (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z := by
    change (∫ x, E x*deriv U x ∂μ) = _
    rw [← integral_congr_ae he1,hE,hZ]
    field_simp [ht.ne'] <;> ring
  refine ⟨hUI,h1I,h1E,?_⟩
  by_cases hσ : L.σ = 0
  · simp [hσ]
  · have hs : 0 < L.σ := lt_of_le_of_ne L.σ_nonneg (Ne.symm (show L.σ ≠ 0 from hσ))
    have hA0 := hA0 hs
    have hb := bv_scale_weighted_deriv_transform_of_boundary L d A hA θ ht.le hψ
      (hA.2.2.1 0 (mem_Ici.mpr le_rfl)) (fun x hx => hA1 x hx) hI hE
    rw [hA0,sub_zero] at hb
    have hp : 0 < θ*(L.ψ θ-d)⁻¹ := mul_pos ht (inv_pos.mpr (sub_pos.mpr hψ))
    have hDI : IntegrableOn (fun x => E x*deriv A x) (Ioi 0) := by
      by_contra hn
      change ¬ Integrable (fun x => E x*deriv A x) μ at hn
      rw [integral_undef hn] at hb
      exact hp.ne' hb.symm
    have hEq : (fun x => (L.σ^2/2)*(E x*deriv A x)) =ᵐ[μ]
        fun x => E x*(L.σ^2/2*iteratedDeriv 2 U x) := by
      filter_upwards [hpos] with x hx
      have hh := avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv L d A hA x hx
      change iteratedDeriv 2 U x = deriv A x at hh
      rw [hh]
      ring
    refine ⟨(hDI.const_mul _).congr hEq,?_⟩
    change (∫ x, E x*(L.σ^2/2*iteratedDeriv 2 U x) ∂μ) = (L.σ^2/2)*θ^2*Z
    rw [← integral_congr_ae hEq,integral_const_mul,hb,hZ]
    field_simp [ht.ne'] <;> ring

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) 
    (d : ℝ) (θ0 : ℝ) (hθ0 : 0 ≤ θ0) (hDom : ∀ θ > θ0, d < L.ψ θ)
    (A : ℝ → ℝ) (hA0 : 0 < L.σ → A 0 = 0) (hA : IsScaleFunction L d A)
    (hAC : ContDiffOn ℝ 1 A (Ioi 0)) :
    ∀ x > 0, discountedGenerator L d (Wbar A) x = 1 := by
  let U := Wbar A
  letI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  obtain ⟨hM,hn,hUZ,hUn⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal A
    hA.1 hA.2.1 hA.2.2.2.1
  obtain ⟨hU,hD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives A
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1
  have hD1 (x : ℝ) (hx : 0 < x) : deriv U x = A x := (hD x hx.ne').deriv
  have hA1 (x : ℝ) (hx : 0 < x) : HasDerivAt A (deriv A x) x :=
    ((hAC.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hUC : ContDiffOn ℝ 2 U (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun x hx => (hD x (show 0 < x from hx).ne').differentiableAt.differentiableWithinAt
    · exact hAC.congr (fun x hx => hD1 x hx)
  have hGC := Noba2018.Periodic.Bridges.discountedGeneratorContinuousPositiveBand L d U
    hU hUZ hUC
  apply ofDomainUniqueness L d θ0 hθ0 hDom A hA hGC
  intro θ hθ hψ
  obtain ⟨hUI,h1I,h1E,h2I,h2E⟩ := weightedJetsOfOrigin L d A hA0
    hA hA1 hD1 θ hθ hψ
  obtain ⟨hKI,hFI⟩ := Noba2018.Periodic.Bridges.scalePrimitiveWeightedJumpProduct
    L θ hθ.le A hM hn hUZ hUn hD1 hUI h1I h1E
  exact Noba2018.Periodic.Bridges.discountedGeneratorLaplaceAssembly L d θ U
    hUI h1I h1E h2I h2E hKI hFI
