-- Prove2me | solution 1 for total_variance_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:03.385035+00:00
-- url     : https://prove2.me/submissions/d21e4fb5-fa19-478b-b5bd-cd6ea7510a8b

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Theorems.hex_ac.hex_0f.Thm_map_update_prod_pi
import Theorems.hex_ac.hex_7f.Thm_condExpExceptCoord_expectation
import Theorems.hex_d5.hex_74.Thm_expectation_sq_diff_eq_expectation_condVar
import Theorems.hex_5e.hex_00.Thm_integral_mul_condExpExceptCoord

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
theorem _root_.solution (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf : MemLp f 2 μˢ) :
    variance f μˢ = ∫ x, condVarExceptCoord (μs := μs) i f x ∂μˢ +
                   variance (condExpExceptCoord (μs := μs) i f) μˢ := by
  -- Expand variances using variance_eq_sub
  rw [variance_eq_sub hf]
  -- For the second variance, need MemLp for condExpExceptCoord i f
  have hcond_memLp : MemLp (condExpExceptCoord (μs := μs) i f) 2 μˢ := by
    -- First show integrability of condExpExceptCoord
    have hcond_int : Integrable (condExpExceptCoord (μs := μs) i f) μˢ := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                 (μˢ.prod (μs i)) μˢ := by
        constructor
        · exact measurable_update' (a := i)
        · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
            (measurable_update' (a := i)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi i
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
        hmp.integrable_comp (hf.integrable one_le_two).aestronglyMeasurable |>.mpr (hf.integrable one_le_two)
      unfold condExpExceptCoord
      simpa [Pi.pow_apply] using hg_int.integral_prod_left
    -- Show (condExpExceptCoord)² is integrable via Jensen bound
    have hf2 := hf.integrable_sq
    have hcond_sq_int : Integrable (condExpExceptCoord (μs := μs) i (f ^ 2)) μˢ := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                 (μˢ.prod (μs i)) μˢ := by
        constructor
        · exact measurable_update' (a := i)
        · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
            (measurable_update' (a := i)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi i
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => (f ^ 2) (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
        hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
      unfold condExpExceptCoord
      simpa [Pi.pow_apply] using hg_int.integral_prod_left
    have hf2_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y) ^ 2) (μs i) := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                 (μˢ.prod (μs i)) μˢ := by
        constructor
        · exact measurable_update' (a := i)
        · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
            (measurable_update' (a := i)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi i
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => (f ^ 2) (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
        hmp.integrable_comp hf2.aestronglyMeasurable |>.mpr hf2
      exact hg_int.prod_right_ae
    have hf_slice_ae : ∀ᵐ x ∂μˢ, Integrable (fun y => f (Function.update x i y)) (μs i) := by
      have hmp : MeasurePreserving (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2)
                 (μˢ.prod (μs i)) μˢ := by
        constructor
        · exact measurable_update' (a := i)
        · have hg : Measurable (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) :=
            (measurable_update' (a := i)).comp measurable_swap
          calc Measure.map (fun p : (Fin n → Ω) × Ω => Function.update p.1 i p.2) (μˢ.prod (μs i))
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1)
                (Measure.map Prod.swap (μˢ.prod (μs i))) := (Measure.map_map hg measurable_swap).symm
            _ = Measure.map (fun q : Ω × (Fin n → Ω) => Function.update q.2 i q.1) ((μs i).prod μˢ) := by
                rw [Measure.prod_swap]
            _ = μˢ := map_update_prod_pi i
      have hg_int : Integrable (fun p : (Fin n → Ω) × Ω => f (Function.update p.1 i p.2)) (μˢ.prod (μs i)) :=
        hmp.integrable_comp (hf.integrable one_le_two).aestronglyMeasurable |>.mpr (hf.integrable one_le_two)
      exact hg_int.prod_right_ae
    have hsq_int : Integrable (fun z => (condExpExceptCoord (μs := μs) i f z)^2) μˢ := by
      apply Integrable.mono' hcond_sq_int
      · exact hcond_int.aestronglyMeasurable.pow 2
      · filter_upwards [hf_slice_ae, hf2_slice_ae] with x hslice_int hslice_sq_int
        rw [Real.norm_eq_abs, abs_sq]
        have hslice_memLp : MemLp (fun y => f (Function.update x i y)) 2 (μs i) := by
          rw [memLp_two_iff_integrable_sq hslice_int.aestronglyMeasurable]
          exact hslice_sq_int
        have hvar := variance_nonneg (fun y => f (Function.update x i y)) (μs i)
        rw [variance_eq_sub hslice_memLp] at hvar
        simp only [condExpExceptCoord, Pi.pow_apply] at *
        linarith
    rw [memLp_two_iff_integrable_sq hcond_int.aestronglyMeasurable]
    exact hsq_int
  rw [variance_eq_sub hcond_memLp]
  have htower := condExpExceptCoord_expectation (μs := μs) i f (hf.integrable one_le_two)
  rw [htower]
  have hf2_int : Integrable (fun x => (f x - condExpExceptCoord (μs := μs) i f x)^2) μˢ := by
    have hdiff_memLp : MemLp (fun x => f x - condExpExceptCoord (μs := μs) i f x) 2 μˢ :=
      hf.sub hcond_memLp
    exact hdiff_memLp.integrable_sq
  have hcondVar := expectation_sq_diff_eq_expectation_condVar (f := f) i (hf.integrable one_le_two) hf2_int
  rw [← hcondVar]
  have h_expand : ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ =
      ∫ x, (f x)^2 ∂μˢ - 2 * ∫ x, f x * condExpExceptCoord (μs := μs) i f x ∂μˢ +
      ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
    have hf2_int' := hf.integrable_sq
    have hsq_int : Integrable (fun x => (condExpExceptCoord (μs := μs) i f x)^2) μˢ :=
      hcond_memLp.integrable_sq
    have hprod_int : Integrable (fun x => f x * condExpExceptCoord (μs := μs) i f x) μˢ :=
      hf.integrable_mul hcond_memLp
    have h2prod_int : Integrable (fun x => 2 * f x * condExpExceptCoord (μs := μs) i f x) μˢ := by
      have : (fun x => 2 * f x * condExpExceptCoord (μs := μs) i f x) =
             (fun x => 2 * (f x * condExpExceptCoord (μs := μs) i f x)) := by ext x; ring
      rw [this]; exact hprod_int.const_mul 2
    have h_sq_expand : ∀ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 =
        (f x)^2 - 2 * f x * condExpExceptCoord (μs := μs) i f x +
        (condExpExceptCoord (μs := μs) i f x)^2 := by
      intro x; ring
    calc ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ
        = ∫ x, ((f x)^2 - 2 * f x * condExpExceptCoord (μs := μs) i f x +
              (condExpExceptCoord (μs := μs) i f x)^2) ∂μˢ := by
          congr 1 with x; exact h_sq_expand x
      _ = ∫ x, ((f x)^2 - 2 * f x * condExpExceptCoord (μs := μs) i f x) ∂μˢ +
          ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
          apply integral_add _ hsq_int
          exact hf2_int'.sub h2prod_int
      _ = ∫ x, (f x)^2 ∂μˢ - ∫ x, 2 * f x * condExpExceptCoord (μs := μs) i f x ∂μˢ +
          ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
          rw [integral_sub hf2_int' h2prod_int]
      _ = ∫ x, (f x)^2 ∂μˢ - 2 * ∫ x, f x * condExpExceptCoord (μs := μs) i f x ∂μˢ +
          ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
          congr 1
          have : ∫ x, 2 * f x * condExpExceptCoord (μs := μs) i f x ∂μˢ =
                 2 * ∫ x, f x * condExpExceptCoord (μs := μs) i f x ∂μˢ := by
            have heq : (fun x => 2 * f x * condExpExceptCoord (μs := μs) i f x) =
                       (fun x => 2 * (f x * condExpExceptCoord (μs := μs) i f x)) := by ext x; ring
            rw [heq, integral_const_mul]
          linarith [this]
  have hproj := integral_mul_condExpExceptCoord (μs := μs) i f (hf.integrable one_le_two)
                  hf.integrable_sq
  have h_key : ∫ x, (f x - condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ =
      ∫ x, (f x)^2 ∂μˢ - ∫ x, (condExpExceptCoord (μs := μs) i f x)^2 ∂μˢ := by
    rw [h_expand, hproj]; ring
  simp only [Pi.pow_apply]
  rw [h_key]
  ring
