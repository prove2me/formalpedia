-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.secondScalePrimitiveNoStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:51:22.491484+00:00
-- url     : https://prove2.me/submissions/af01af41-5bfe-42b4-b55f-0238ae01a8ce

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_c4.hex_22.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJumpProduct
import Theorems.hex_9f.hex_30.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLaplaceAssembly
import Theorems.hex_35.hex_72.Thm_Noba2018_Periodic_Bridges_discountedGeneratorContinuousPositiveBand
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A) :
    ∀ x > 0, discountedGenerator L d (Wdouble A) x = x := by
  let B := Wbar A
  let U := Wdouble A
  letI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  obtain ⟨_,_,hBZ,hBN⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal A
    hA.1 hA.2.1 hA.2.2.2.1
  obtain ⟨hBC,hBD,hUD⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives A
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1
  have hBM : Monotone B := by
    intro x y hxy
    have hi (a b : ℝ) : IntervalIntegrable A volume a b := by
      exact ((Noba2018.Periodic.Bridges.scalePrimitiveCausal A hA.1 hA.2.1 hA.2.2.2.1).1).intervalIntegrable
    have hH := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
    have h0 := intervalIntegral.integral_nonneg (μ := volume) hxy (fun z hz =>
      (Noba2018.Periodic.Bridges.scalePrimitiveCausal A hA.1 hA.2.1 hA.2.2.2.1).2.1 z)
    change Wbar A x+_ = Wbar A y at hH
    change B x ≤ B y
    linarith
  obtain ⟨_,_,hUZ,hUN⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal B
    hBZ (fun t _ => hBN t) (hBM.monotoneOn (Ici 0))
  have hB1 : ContDiffOn ℝ 1 B (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun t ht => (hBD t (show 0 < t from ht).ne').differentiableAt.differentiableWithinAt
    · exact (contDiffOn_zero.2 (hA.2.2.1.mono Ioi_subset_Ici_self)).congr
        (fun t ht => (hBD t (show 0 < t from ht).ne').deriv)
  have hU2 : ContDiffOn ℝ 2 U (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun t _ => (hUD t).differentiableAt.differentiableWithinAt
    · exact hB1.congr (fun t _ => (hUD t).deriv)
  have hUcont : Continuous U := continuous_iff_continuousAt.2 (fun t => (hUD t).continuousAt)
  have hGC := Noba2018.Periodic.Bridges.discountedGeneratorContinuousPositiveBand L d U
    hUcont hUZ hU2
  have hRoot := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hL d hd
  refine continuousOn_Ioi_eq_of_laplace_eq_signed (discountedGenerator L d U) id
    (phi L d) hGC continuousOn_id ?_
  intro θ hθ
  have ht := hRoot.1.trans hθ
  have hψ := (hRoot.2.2 θ ht.le).1 hθ
  let E := fun t : ℝ => Real.exp (-(θ*t))
  obtain ⟨hAI,hAE⟩ := hA.2.2.2.2 θ ht.le hψ
  obtain ⟨hBI,hBE⟩ := positive_laplace_interval_primitive_real A θ ht hAI
  obtain ⟨hUI,hUE⟩ := positive_laplace_interval_primitive_real B θ ht hBI
  change IntegrableOn (fun t => E t * B t) (Ioi 0) at hBI
  change (∫ t in Ioi (0 : ℝ), E t * B t) = (∫ t in Ioi (0 : ℝ), E t * A t) / θ at hBE
  change (∫ t in Ioi (0 : ℝ), E t * U t) = (∫ t in Ioi (0 : ℝ), E t * B t) / θ at hUE
  change (∫ t in Ioi (0 : ℝ), E t * A t) = _ at hAE
  have h1 (t : ℝ) : deriv U t = B t := (hUD t).deriv
  have h2 (t : ℝ) (ht' : 0 < t) : iteratedDeriv 2 U t = A t := by
    rw [show iteratedDeriv 2 U = deriv (deriv U) by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := U)),funext h1]
    exact (hBD t ht'.ne').deriv
  have hP : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), 0 < t := ae_restrict_mem measurableSet_Ioi
  have h2eq : (fun t => (L.σ^2/2)*(E t*A t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t => E t*(L.σ^2/2*iteratedDeriv 2 U t) := hP.mono fun t ht' => by
        change (L.σ^2/2)*(E t*A t) = E t*(L.σ^2/2*iteratedDeriv 2 U t)
        rw [h2 t ht']
        ring
  have h1I : IntegrableOn (fun t => E t*deriv U t) (Ioi 0) := by simpa only [h1] using hBI
  have h1E : (∫ t in Ioi (0 : ℝ), E t*deriv U t) =
      θ*(∫ t in Ioi (0 : ℝ), E t*U t) := by
    simp only [h1]
    rw [hUE]
    field_simp [ht.ne'] <;> ring
  obtain ⟨hKI,hFI⟩ := Noba2018.Periodic.Bridges.scalePrimitiveWeightedJumpProduct
    L θ ht.le B hBM hBN hUZ hUN (fun t _ => h1 t) hUI h1I h1E
  have h2I := (hAI.const_mul (L.σ^2/2)).congr h2eq
  have h2E : (∫ t in Ioi (0 : ℝ), E t*(L.σ^2/2*iteratedDeriv 2 U t)) =
      (L.σ^2/2)*θ^2*(∫ t in Ioi (0 : ℝ), E t*U t) := by
    rw [← integral_congr_ae h2eq,integral_const_mul,hUE,hBE]
    field_simp [ht.ne'] <;> ring
  obtain ⟨hRI,hRE⟩ := Noba2018.Periodic.Bridges.discountedGeneratorLaplaceAssembly L d θ U
    hUI h1I h1E h2I h2E hKI hFI
  obtain ⟨hcI,hcE⟩ := positive_laplace_constant_reference θ ht
  obtain ⟨hrI,hrE⟩ := positive_laplace_interval_primitive_real (fun _ => 1) θ ht
    (by simpa only [mul_one] using hcI)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hrI hrE
  refine ⟨?_,?_,?_⟩
  · simpa only [neg_mul] using hRI
  · simpa only [neg_mul,id_eq] using hrI
  · simp only [neg_mul,id_eq]
    rw [hRE,hrE,hcE]
    change (L.ψ θ-d)*(∫ t in Ioi (0 : ℝ), E t * U t) = 1/θ/θ
    rw [hUE,hBE,hAE]
    field_simp [ht.ne',(sub_pos.mpr hψ).ne'] <;> ring
