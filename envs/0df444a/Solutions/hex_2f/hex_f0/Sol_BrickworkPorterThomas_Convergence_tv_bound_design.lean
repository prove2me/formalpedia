-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.tv_bound_design
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:04.748642+00:00
-- url     : https://prove2.me/submissions/beacc190-3238-40d7-89aa-75fd660abefa

import Theorems.hex_46.hex_51.Thm_BrickworkPorterThomas_Convergence_analytic_core
import Theorems.hex_da.hex_0d.Thm_BrickworkPorterThomas_Convergence_design_mass_moments
import Theorems.hex_d6.hex_48.Thm_BrickworkPorterThomas_Convergence_output_basic
import Theorems.hex_c6.hex_73.Thm_BrickworkPorterThomas_Convergence_haar_mass_moments
import Theorems.hex_43.hex_58.Thm_BrickworkPorterThomas_Convergence_haar_mass_law
import Theorems.hex_18.hex_71.Thm_BrickworkPorterThomas_Convergence_beta_shift
import Theorems.hex_36.hex_7a.Thm_BrickworkPorterThomas_Convergence_output_shift
import Theorems.hex_ff.hex_b0.Thm_BrickworkPorterThomas_Convergence_inverse_moment
open MeasureTheory
open BrickworkPorterThomas.Convergence
namespace BPTTvAux
lemma tvDist_le_one {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : FoundationsRL.DECLower.tvDist μ ν ≤ 1 := by
  unfold FoundationsRL.DECLower.tvDist
  apply ciSup_le
  intro s
  have h1 : (μ s.1).toReal ≤ 1 := by
    have := prob_le_one (μ := μ) (s := s.1)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h2 : (ν s.1).toReal ≤ 1 := by
    have := prob_le_one (μ := ν) (s := s.1)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h3 : 0 ≤ (μ s.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (ν s.1).toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith
instance haarSU_prob (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (haarSU ι) := ⟨Measure.haarMeasure_self⟩
def e0 (N : ℕ) : Bits N → ℂ := Pi.single (zeroBits N) 1
lemma e0_norm (N : ℕ) : ∑ y, ‖e0 N y‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (zeroBits N)]
  · simp [e0]
  · intro y _ hy; simp [e0, Pi.single_apply, hy]
  · simp
lemma mulVec_e0 {N : ℕ} (V : QMat N) (y : Bits N) : (Matrix.mulVec V (e0 N)) y = V y (zeroBits N) := by
  simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
lemma haarOutputLaw_eq_beta (M : ℕ) (hM : 1 ≤ M) (b : Bits (2 * M)) :
    haarOutputLaw (2 * M) b =
      ProbabilityTheory.betaMeasure 1 ((2 ^ (2 * M) - 1 : ℕ) : ℝ) := by
  have h2 : 1 < 2 ^ (2 * M) := Nat.one_lt_two_pow (by omega)
  have := (haar_mass_law (2 * M) (e0 (2 * M)) (e0_norm _) {b} (by simp)
    (by simpa using h2)).1
  simp only [Finset.sum_singleton, Finset.card_singleton, mulVec_e0, Nat.cast_one] at this
  rw [← this]
  rfl
lemma prod_le_factorial (D : ℝ) (hD : 0 < D) (j : ℕ) :
    ∏ i ∈ Finset.range j, ((1 : ℝ) + i) / (D + i) ≤ (j.factorial : ℝ) / D ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    have hpos : 0 ≤ ∏ i ∈ Finset.range j, ((1 : ℝ) + i) / (D + i) :=
      Finset.prod_nonneg fun i _ => by positivity
    have hstep : ((1 : ℝ) + j) / (D + j) ≤ (j + 1 : ℝ) / D := by
      rw [div_le_div_iff₀ (by positivity) hD]
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc (∏ i ∈ Finset.range j, ((1 : ℝ) + i) / (D + i)) * (((1 : ℝ) + j) / (D + j))
        ≤ ((j.factorial : ℝ) / D ^ j) * ((j + 1 : ℝ) / D) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = _ := by push_cast; field_simp
lemma haar_moment_le (M : ℕ) (b : Bits (2 * M)) (j : ℕ) :
    ∫ x, x ^ j ∂haarOutputLaw (2 * M) b ≤ (j.factorial : ℝ) / ((2 : ℝ) ^ (2 * M)) ^ j := by
  have hob := output_basic M 0 b
  rw [hob.2.2.2.2.2 j]
  have hm := haar_mass_moments (2 * M) (e0 (2 * M)) (e0_norm _) {b} j
  simp only [Finset.sum_singleton, Finset.card_singleton, mulVec_e0] at hm
  have heq : ∫ U, (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarLaw (2 * M) =
      ∫ V, (‖(V : QMat (2 * M)) b (zeroBits (2 * M))‖ ^ 2) ^ j ∂haarSU (Bits (2 * M)) := by
    unfold haarLaw
    rw [integral_map continuous_subtype_val.measurable.aemeasurable]
    exact (by fun_prop : Continuous fun U : QMat (2 * M) =>
      (‖U b (zeroBits (2 * M))‖ ^ 2) ^ j).aestronglyMeasurable
  rw [heq, hm]
  rw [Nat.cast_one]
  exact prod_le_factorial _ (by positivity) j
lemma depth_zero_not_design (M k : ℕ) (hM : 1 ≤ M) (hk : 2 ≤ k) :
    ¬ IsApproxDesign (circuitLaw M 0) k (designTol M k) := by
  intro hdes
  set b : Bits (2 * M) := zeroBits (2 * M)
  have h := design_mass_moments M 0 k 1 {b} (by omega)
  simp only [Finset.sum_singleton, pow_one] at h
  have hc : ∫ U, ‖U b (zeroBits (2 * M))‖ ^ 2 ∂circuitLaw M 0 = 1 := by
    unfold circuitLaw
    have hmeas : AEMeasurable (circuitMat M 0) (gateLaw M 0) := by
      have : circuitMat M 0 = fun _ => 1 := by
        funext g; simp [circuitMat]
      rw [this]; exact aemeasurable_const
    rw [integral_map hmeas (by fun_prop : Continuous fun U : QMat (2 * M) =>
      ‖U b (zeroBits (2 * M))‖ ^ 2).aestronglyMeasurable]
    have : (fun g => ‖circuitMat M 0 g b (zeroBits (2 * M))‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext g; simp [circuitMat, b]
    rw [this]
    haveI : IsProbabilityMeasure (gateLaw M 0) := by unfold gateLaw; infer_instance
    simp
  have hh : ∫ U, ‖U b (zeroBits (2 * M))‖ ^ 2 ∂haarLaw (2 * M) = 1 / (2 : ℝ) ^ (2 * M) := by
    have hm := haar_mass_moments (2 * M) (e0 (2 * M)) (e0_norm _) {b} 1
    simp only [Finset.sum_singleton, Finset.card_singleton, mulVec_e0, pow_one,
      Finset.prod_range_one, Nat.cast_zero, add_zero, Nat.cast_one] at hm
    unfold haarLaw
    rw [integral_map continuous_subtype_val.measurable.aemeasurable
      (by fun_prop : Continuous fun U : QMat (2 * M) =>
        ‖U b (zeroBits (2 * M))‖ ^ 2).aestronglyMeasurable]
    exact hm
  rw [hc, hh] at h
  have hdes' : designError (circuitLaw M 0) k ≤ designTol M k := hdes
  have hd4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * M) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
  have htol : designTol M k ≤ 1 / 16 := by
    unfold designTol
    have h1 : ((2 : ℝ) ^ (2 * M))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using hd4
    have h0 : 0 ≤ ((2 : ℝ) ^ (2 * M))⁻¹ := by positivity
    calc ((2 : ℝ) ^ (2 * M))⁻¹ ^ k ≤ ((2 : ℝ) ^ (2 * M))⁻¹ ^ 2 :=
          pow_le_pow_of_le_one h0 (by linarith) hk
      _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 1 / 16 := by norm_num
  have hlhs : 3 / 4 ≤ |1 - 1 / (2 : ℝ) ^ (2 * M)| := by
    have : 1 / (2 : ℝ) ^ (2 * M) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [abs_of_nonneg (by linarith)]; linarith
  linarith
end BPTTvAux
open BPTTvAux in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (M l k : ℕ) (b : Bits (2 * M)), 1 ≤ M → 2 ≤ k →
    IsApproxDesign (circuitLaw M l) k (designTol M k) →
    FoundationsRL.DECLower.tvDist (outputLaw M l b) (haarOutputLaw (2 * M) b) ≤
      C * Real.sqrt (Real.log k / k) := by
  obtain ⟨A, K, hA, hK, _, hIM⟩ := inverse_moment
  set A₁ := max (3 * K) 1 with hA₁
  have hA₁pos : 0 < A₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨C₀, hC₀, hAC⟩ := analytic_core A₁ hA₁pos
  refine ⟨max C₀ 4, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro M l k b hM hk hdes
  have hob := output_basic M l b
  haveI := hob.1
  haveI := hob.2.2.1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  have hsqrt0 : 0 ≤ Real.sqrt (Real.log k / k) := Real.sqrt_nonneg _
  by_cases hk8 : k < 8
  · 
    have hlog2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlk : Real.log 2 ≤ Real.log k :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
    have h16 : 1 / 16 ≤ Real.log k / k := by
      rw [div_le_div_iff₀ (by norm_num) hk0]; nlinarith
    have hs : 1 / 4 ≤ Real.sqrt (Real.log k / k) := by
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h16
    calc FoundationsRL.DECLower.tvDist (outputLaw M l b) (haarOutputLaw (2 * M) b) ≤ 1 :=
          tvDist_le_one _ _
      _ ≤ 4 * Real.sqrt (Real.log k / k) := by linarith
      _ ≤ max C₀ 4 * Real.sqrt (Real.log k / k) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt0
  push Not at hk8
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl; exact absurd hdes (depth_zero_not_design M k hM hk)
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  set d : ℝ := (2 : ℝ) ^ (2 * M) with hd
  have hdpos : 0 < d := by positivity
  have hd2 : 2 ≤ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (0 : ℕ) < M := by omega
  have hR := (hIM M l' k ⟨0, hp⟩ b hM hk8 hdes).2
  have hshiftP : ∀ s : ℝ, FoundationsRL.DECLower.tvDist (outputLaw M (l' + 1) b)
      ((outputLaw M (l' + 1) b).map (· + s)) ≤ A₁ * d * |s| := by
    intro s
    have := output_shift M l' b ⟨0, hp⟩ K hM hR s
    calc _ ≤ 3 * K * (2 : ℝ) ^ (2 * M) * |s| := this
      _ ≤ A₁ * d * |s| := by
          have : 3 * K ≤ A₁ := le_max_left _ _
          have h0 : 0 ≤ d * |s| := by positivity
          nlinarith
  have hQ := haarOutputLaw_eq_beta M hM b
  have hshiftQ : ∀ s : ℝ, FoundationsRL.DECLower.tvDist (haarOutputLaw (2 * M) b)
      ((haarOutputLaw (2 * M) b).map (· + s)) ≤ A₁ * d * |s| := by
    intro s
    have h2 : 2 ≤ 2 ^ (2 * M) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb := beta_shift (2 ^ (2 * M)) h2 1 one_pos s
    have hid : (ProbabilityTheory.betaMeasure 1 ((2 ^ (2 * M) - 1 : ℕ) : ℝ)).map
        (fun x => (1 : ℝ) * x) = ProbabilityTheory.betaMeasure 1 ((2 ^ (2 * M) - 1 : ℕ) : ℝ) := by
      simp only [one_mul]; exact Measure.map_id
    rw [hid] at hb
    rw [hQ]
    calc _ ≤ ((2 ^ (2 * M) - 1 : ℕ) : ℝ) * |s| / 1 := hb
      _ ≤ A₁ * d * |s| := by
          rw [div_one]
          have h3 : ((2 ^ (2 * M) - 1 : ℕ) : ℝ) ≤ d := by
            rw [hd]; push_cast [Nat.one_le_two_pow]; linarith
          have h4 : d ≤ A₁ * d := le_mul_of_one_le_left hdpos.le (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right (h3.trans h4) (abs_nonneg _)
  have hmom : ∀ j ≤ k, |∫ x, x ^ j ∂outputLaw M (l' + 1) b - ∫ x, x ^ j ∂haarOutputLaw (2 * M) b|
      ≤ (d ^ k)⁻¹ := by
    intro j hj
    rw [hob.2.2.2.2.1 j, hob.2.2.2.2.2 j]
    have := design_mass_moments M (l' + 1) k j {b} hj
    simp only [Finset.sum_singleton] at this
    calc _ ≤ designError (circuitLaw M (l' + 1)) k := this
      _ ≤ designTol M k := hdes
      _ = (d ^ k)⁻¹ := by unfold designTol; rw [inv_pow]
  have hmomQ : ∀ j ≤ k, ∫ x, x ^ j ∂haarOutputLaw (2 * M) b ≤ (j.factorial : ℝ) / d ^ j :=
    fun j _ => haar_moment_le M b j
  have := hAC (outputLaw M (l' + 1) b) (haarOutputLaw (2 * M) b) k d hob.1 hob.2.2.1
    hob.2.1 hob.2.2.2.1 hk hd2 hmom hmomQ hshiftP hshiftQ
  calc _ ≤ C₀ * Real.sqrt (Real.log k / k) := this
    _ ≤ max C₀ 4 * Real.sqrt (Real.log k / k) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt0
