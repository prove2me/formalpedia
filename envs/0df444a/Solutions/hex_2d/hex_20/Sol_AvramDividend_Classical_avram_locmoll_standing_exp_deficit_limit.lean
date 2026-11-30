-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_standing_exp_deficit_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:47:57.525068+00:00
-- url     : https://prove2.me/submissions/b3b89cae-2e74-4e93-af29-a2de82c066ad

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Theorems.hex_0e.hex_75.Thm_AvramDividend_Classical_avram_ja18g_original_large_negative_signed_mark_integrable
import Theorems.hex_ec.hex_bf.Thm_AvramDividend_Classical_avram_ja18_standing_X_integrable_fixedtime
import Theorems.hex_a0.hex_06.Thm_AvramDividend_Classical_avram_locmoll_standing_mean_triplet
import Theorems.hex_20.hex_c8.Thm_AvramDividend_Classical_levy_transition_exponential_right_generator
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Identify the exponential deficit using the original first moment. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    (∀ t : ℝ≥0, Integrable (fun ω => Real.exp (X.X t ω)-1-X.X t ω) P) ∧
    IntegrableOn (fun z : ℝ => Real.exp z-1-z) (Iio 0) X.ν ∧
    X.ψ 1 = X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν) + X.σ^2/2 +
      (∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν) ∧
    Tendsto (fun h : ℝ => (∫ ω, Real.exp (X.X h.toNNReal ω)-1-X.X h.toNNReal ω ∂P)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2/2 + ∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν)) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let k (z : ℝ) := Real.exp z-1-z*(Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) z
  let j (z : ℝ) := (Iic (-1 : ℝ)).indicator id z
  have hk : IntegrableOn k (Iio 0) X.ν := by
    simpa only [k,one_mul] using exp_compensated_jump_integrable_levy X 1 zero_le_one
  have hj0 : IntegrableOn id (Iic (-1 : ℝ)) X.ν :=
    avram_ja18g_original_large_negative_signed_mark_integrable X hX
  have hj : Integrable j X.ν := (integrable_indicator_iff measurableSet_Iic).2 hj0
  have heq : (fun z : ℝ => Real.exp z-1-z) =ᵐ[X.ν.restrict (Iio 0)]
      (fun z => k z-j z) := by
    filter_upwards [self_mem_ae_restrict (μ := X.ν) measurableSet_Iio] with z hz
    have hz0 : z < 0 := hz
    by_cases h : z ≤ -1
    · have hn : z ∉ Ioo (-1 : ℝ) 1 := fun hh => (not_le_of_gt hh.1) h
      have hm : z ∈ Iic (-1 : ℝ) := h
      simp [k,j,indicator_of_mem hm,indicator_of_notMem hn]
    · have hm : z ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_not_ge h,by linarith⟩
      have hn : z ∉ Iic (-1 : ℝ) := h
      simp [k,j,indicator_of_mem hm,indicator_of_notMem hn]
  have hjr : Integrable j (X.ν.restrict (Iio 0)) := hj.mono_measure Measure.restrict_le_self
  have hdi : IntegrableOn (fun z : ℝ => Real.exp z-1-z) (Iio 0) X.ν :=
    (hk.sub hjr).congr heq.symm
  have hjint : (∫ z in Iio (0 : ℝ), j z ∂X.ν) =
      ∫ z in Iic (-1 : ℝ), z ∂X.ν := by
    dsimp [j]
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    rw [inter_eq_left.mpr (show Iic (-1 : ℝ) ⊆ Iio 0 from fun z hz => by
      have hz' : z ≤ (-1 : ℝ) := hz
      exact lt_of_le_of_lt hz' (by norm_num))]
    rfl
  have hde : (∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν) =
      (∫ z in Iio (0 : ℝ), k z ∂X.ν)-(∫ z in Iic (-1 : ℝ), z ∂X.ν) := by
    rw [integral_congr_ae heq, integral_sub hk hjr,hjint]
  have hpsi : X.ψ 1 = X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν) + X.σ^2/2 +
      (∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν) := by
    rw [hde]
    change X.c*1+X.σ^2*1^2/2+
      (∫ z in Iio (0 : ℝ), Real.exp (1*z)-1-1*z*(Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) z ∂X.ν) = _
    simp only [one_mul,one_pow,mul_one]
    change X.c+X.σ^2/2+(∫ z in Iio (0 : ℝ), k z ∂X.ν) = _
    ring
  have hVi (t : ℝ≥0) : Integrable (fun ω => Real.exp (X.X t ω)) P := by
    simpa using (X.laplace t 1 zero_le_one).1
  have hXi := avram_ja18_standing_X_integrable_fixedtime X hX
  refine ⟨fun t => ((hVi t).sub (integrable_const _)).sub (hXi t),hdi,hpsi,?_⟩
  have hA := levy_transition_exponential_right_generator X 1 0 zero_le_one
  rw [generator_exp_eq_psi X 1 0] at hA
  have hA' : Tendsto (fun h : ℝ => ((∫ ω, Real.exp (X.X h.toNNReal ω) ∂P)-1)/h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.ψ 1)) := by
    simpa [div_eq_mul_inv,mul_comm] using hA
  let m := X.c + (∫ z in Iic (-1 : ℝ), z ∂X.ν)
  have ht := hA'.sub (tendsto_const_nhds (x := m) (f := 𝓝[>] (0 : ℝ)))
  have hlim : X.ψ 1-m = X.σ^2/2+
      (∫ z in Iio (0 : ℝ), Real.exp z-1-z ∂X.ν) := by dsimp [m]; linarith
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hi : Integrable (fun ω => Real.exp (X.X h.toNNReal ω)-1) P :=
    (hVi h.toNNReal).sub (integrable_const (1 : ℝ))
  rw [integral_sub hi (hXi h.toNNReal),
    integral_sub (hVi h.toNNReal) (integrable_const (1 : ℝ)),integral_const,
    probReal_univ,one_smul,avram_locmoll_standing_mean_triplet X hX,
    Real.coe_toNNReal _ hh'.le]
  change _ - m = _
  field_simp
  <;> ring
