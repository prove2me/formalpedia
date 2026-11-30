-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_real_horizon_predictable_quadratic_L2_rate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:30:01.288604+00:00
-- url     : https://prove2.me/submissions/3406f51f-63a7-4e96-a36f-625755e34c65

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_a3.hex_95.Thm_AvramDividend_Classical_avram_ga_predictable_centered_quadratic_mesh_L2_diagonal_bound
import Theorems.hex_f9.hex_ad.Thm_AvramDividend_Classical_avram_gb42_bounded_original_gaussian_quadratic_cell
import Theorems.hex_be.hex_3f.Thm_AvramDividend_Classical_avram_ubv_gauss13_localise_original_general_interval_fourth_moment_le_three_dt_sq
import Theorems.hex_58.hex_ee.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_gaussian_deterministic_quadratic_residual_condExp_zero

open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-- Uniformly bounded predictable weights on any real horizon give
the centred-square Gaussian mesh error an O(1/(m+1)) second moment. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hν : X.ν = 0) (hσ : 0 < X.σ)
    (T : ℝ≥0) (H : ℕ → ℕ → Ω → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hBound : ∀ m i ω, |H m i ω| ≤ K)
    (hAdapt : ∀ (m i : ℕ), Measurable[𝓕.rightCont
      ((i : ℝ≥0) * (T / ((m+1 : ℕ) : ℝ≥0)))] (H m i)) :
    let δ : ℕ → ℝ≥0 := fun m => T / ((m+1 : ℕ) : ℝ≥0)
    let s : ℕ → ℕ → ℝ≥0 := fun m i => (i : ℝ≥0) * δ m
    let Q : ℕ → Ω → ℝ := fun m ω =>
      ∑ i ∈ Finset.range (m+1), H m i ω *
        ((X.X (s m (i+1)) ω - X.X (s m i) ω -
          (δ m : ℝ) * X.c)^2 - (δ m : ℝ)*X.σ^2)
    ∀ m, Integrable (fun ω => (Q m ω)^2) P ∧
      (∫ ω, (Q m ω)^2 ∂P) ≤
        8*K^2*X.σ^4*(T : ℝ)^2 / ((m : ℝ)+1) := by
  classical
  intro δ s Q m
  letI : IsProbabilityMeasure P := X.isProbability
  have hs : Monotone (s m) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij)
      (show 0 ≤ δ m from zero_le)
  have hnext (i : ℕ) : s m (i+1) = s m i + δ m := by
    dsimp [s]
    push_cast
    ring
  have hdiff (i : ℕ) : s m (i+1) - s m i = δ m := by
    rw [hnext]
    simp
  have hst (i : ℕ) : s m i ≤ s m (i+1) := hs (Nat.le_succ i)
  let F : Filtration ℕ mΩ := {
    seq := fun i => 𝓕.rightCont (s m i)
    mono' := fun i j h => 𝓕.rightCont.mono (hs h)
    le' := fun i => 𝓕.rightCont.le _ }
  let Z : ℕ → Ω → ℝ := fun i ω =>
    X.X (s m (i+1)) ω - X.X (s m i) ω - (δ m : ℝ)*X.c
  let W : ℕ → Ω → ℝ := fun i ω =>
    (Z i ω)^2 - (δ m : ℝ)*X.σ^2
  let U : ℕ → Ω → ℝ := fun i ω => H m i ω * W i ω
  have hXmeas (t : ℝ≥0) : Measurable (X.X t) :=
    (X.adapted t).mono (𝓕.le t) le_rfl
  have hZm (i : ℕ) : Measurable[F (i+1)] (Z i) := by
    have h₁ : Measurable[F (i+1)] (X.X (s m (i+1))) :=
      (X.adapted _).mono (𝓕.le_rightCont _) le_rfl
    have h₂ : Measurable[F (i+1)] (X.X (s m i)) :=
      (X.adapted _).mono
        ((𝓕.le_rightCont _).trans (𝓕.rightCont.mono (hst i))) le_rfl
    exact (h₁.sub h₂).sub measurable_const
  have hHm (i : ℕ) : Measurable (H m i) :=
    (hAdapt m i).mono (𝓕.rightCont.le _) le_rfl
  have hUstrong (i : ℕ) : StronglyMeasurable[F (i+1)] (U i) := by
    have hHnext : Measurable[F (i+1)] (H m i) :=
      (hAdapt m i).mono (𝓕.rightCont.mono (hst i)) le_rfl
    exact (hHnext.mul (((hZm i).pow_const 2).sub measurable_const)).stronglyMeasurable
  have hcell (i : ℕ) : Integrable (fun ω => (U i ω)^2) P ∧
      (∫ ω, (U i ω)^2 ∂P) ≤ 8*K^2*X.σ^4*(δ m : ℝ)^2 := by
    have hFourth :=
      avram_ubv_gauss13_localise_original_general_interval_fourth_moment_le_three_dt_sq
        X hν hσ (s m i) (s m (i+1)) (hst i)
        (((hXmeas _).sub measurable_const).div_const _)
    have hFourth' : (∫⁻ ω, ENNReal.ofReal ((Z i ω / X.σ)^4) ∂P) ≤
        ENNReal.ofReal (3 * (δ m : ℝ)^2) := by
      simpa only [Z, hdiff] using hFourth
    exact avram_gb42_bounded_original_gaussian_quadratic_cell P
      (H m i) (Z i) X.σ (δ m : ℝ) K hσ hK
      (hHm i) (hBound m i) ((hZm i).mono (F.le _) le_rfl) hFourth'
  have hLp (i : ℕ) : MemLp (U i) 2 P :=
    (memLp_two_iff_integrable_sq
      ((hUstrong i).mono (F.le _)).aestronglyMeasurable).2 (hcell i).1
  have hCenter (i : ℕ) : P[U i | F i] =ᵐ[P] 0 := by
    have hh := avram_wave6_03_original_rightCont_gaussian_deterministic_quadratic_residual_condExp_zero
      X hν (s m i) (s m (i+1)) (hst i)
    have hdiffR : (s m (i+1) : ℝ) - (s m i : ℝ) = (δ m : ℝ) := by
      rw [hnext]
      push_cast
      ring
    have hWi : Integrable (W i) P := by
      simpa only [W, Z, hdiffR] using hh.1
    have hWzero : P[W i | F i] =ᵐ[P] (fun _ => (0 : ℝ)) := by
      simpa only [F, W, Z, hdiffR] using hh.2
    have hHsm : StronglyMeasurable[F i] (H m i) := (hAdapt m i).stronglyMeasurable
    have hUi : Integrable (U i) P := (hLp i).integrable (by norm_num)
    have hpull := condExp_mul_of_stronglyMeasurable_left hHsm hUi hWi
    refine hpull.trans ?_
    filter_upwards [hWzero] with ω hω
    simp [Pi.mul_apply, hω]
  have hQ : Q m = fun ω => ∑ i ∈ Finset.range (m+1), U i ω := rfl
  rw [hQ]
  refine ⟨(memLp_finsetSum _ (fun i _ => hLp i)).integrable_sq, ?_⟩
  have hRate :=
    avram_ga_predictable_centered_quadratic_mesh_L2_diagonal_bound
      P F U hLp hUstrong hCenter (m+1) (8*K^2*X.σ^4) (δ m : ℝ)
      (fun i _ => (hcell i).2)
  refine hRate.trans_eq ?_
  have hpos : (m : ℝ)+1 ≠ 0 := by positivity
  simp only [δ, NNReal.coe_div, Nat.cast_add, Nat.cast_one]
  norm_num [NNReal.coe_natCast]
  field_simp [hpos]
  <;> ring
