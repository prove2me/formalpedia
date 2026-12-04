-- Prove2me | solution 1 for MatrixSenseRank.Testing.fact_20
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:55:55.737801+00:00
-- url     : https://prove2.me/submissions/c15b0238-d4d8-4264-a354-6f07de015fab

import Mathlib
import Definitions.hex_06.hex_1d.Def_MatrixSenseRank_Testing_Moments
import Theorems.hex_07.hex_7b.Thm_MatrixSenseRank_Testing_fact_19

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat PowerSeries

namespace MatrixSenseRank.Testing.Dev.Cum

local notation "κ" => cumulantPolynomial

noncomputable def egf (a : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => a n / (n ! : ℝ)

noncomputable def binConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)

lemma egf_binConv (a b : ℕ → ℝ) : egf (binConv a b) = egf a * egf b := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [egf, PowerSeries.coeff_mk, binConv, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose ℝ hi']
  have : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

lemma egf_inj {a b : ℕ → ℝ} (h : egf a = egf b) (n : ℕ) : a n = b n := by
  have := congrArg (PowerSeries.coeff n) h
  simp only [egf, PowerSeries.coeff_mk] at this
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  exact (div_left_inj' hf).mp this

lemma egf_deriv (a : ℕ → ℝ) : PowerSeries.derivative ℝ (egf a) = egf (fun n => a (n + 1)) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [egf, PowerSeries.coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have : (n ! : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma recursion (a : ℕ → ℝ) (h0 : a 0 = 1) (n : ℕ) :
    a (n + 1) = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * κ a (i + 1) * a (n - i) := by
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, h0, cumulantPolynomial,
    Finset.sum_range (fun i => (n.choose i : ℝ) * κ a (i + 1) * a (n - i))]
  push_cast
  ring

lemma egf_rec (a : ℕ → ℝ) (h0 : a 0 = 1) :
    PowerSeries.derivative ℝ (egf a) = egf (fun n => κ a (n + 1)) * egf a := by
  rw [egf_deriv, ← egf_binConv]
  congr 1
  funext n
  exact recursion a h0 n

lemma cum_add (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1) (j : ℕ) (hj : 1 ≤ j) :
    κ (binConv a b) j = κ a j + κ b j := by
  have hc : binConv a b 0 = 1 := by simp [binConv, ha, hb]
  have h1 := egf_rec _ hc
  rw [egf_binConv, Derivation.leibniz, egf_rec a ha, egf_rec b hb] at h1
  have hsum : egf (fun n => κ a (n + 1) + κ b (n + 1))
      = egf (fun n => κ a (n + 1)) + egf (fun n => κ b (n + 1)) := by
    ext n; simp [egf, add_div]
  have h2 : egf (fun n => κ (binConv a b) (n + 1)) * (egf a * egf b)
      = egf (fun n => κ a (n + 1) + κ b (n + 1)) * (egf a * egf b) := by
    rw [← h1, hsum]
    simp only [smul_eq_mul]
    ring
  have hne : egf a * egf b ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.constantCoeff) h
    rw [map_mul, map_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    simp [egf, ha, hb] at this
  have h3 := egf_inj (mul_right_cancel₀ hne h2) (j - 1)
  rwa [Nat.sub_add_cancel hj] at h3

lemma cum_congr (a b : ℕ → ℝ) (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    κ a n = κ b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [cumulantPolynomial]
    | succ n =>
      rw [cumulantPolynomial, cumulantPolynomial, h (n + 1) (by omega) le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      rw [ih (j.val + 1) (by omega) (fun i hi hi' => h i hi (by omega)),
        h (n - j.val) (by omega) (by omega)]

lemma cum_scale (a : ℕ → ℝ) (c : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    κ (fun i => c ^ i * a i) n = c ^ n * κ a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [cumulantPolynomial, cumulantPolynomial, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      rw [ih (j.val + 1) (by omega) (by omega)]
      have : c ^ (n + 1) = c ^ (j.val + 1) * c ^ (n - j.val) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring

lemma moments_of_cum (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1) (l : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ l → κ a j = κ b j) : ∀ j, j ≤ l → a j = b j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    cases j with
    | zero => rw [ha, hb]
    | succ n =>
      rw [recursion a ha n, recursion b hb n]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [h (i + 1) (by omega) (by omega), ih (n - i) (by omega) (by omega)]

/-! ### Laws -/

lemma rawMoment_eq (μ : Measure ℝ) (j : ℕ) : rawMoment μ j = ∫ x, x ^ j ∂μ := by
  simp [rawMoment, ProbabilityTheory.moment]

lemma rawMoment_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : rawMoment μ 0 = 1 := by
  simp [rawMoment_eq]

instance prob_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (independentSum μ ν) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance prob_scaled (c : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (scaledLaw c μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma finite_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q : ℕ)
    (hμ : FiniteMoments μ q) (hν : FiniteMoments ν q) :
    FiniteMoments (independentSum μ ν) q ∧
    ∀ n, n ≤ q → rawMoment (independentSum μ ν) n = binConv (rawMoment μ) (rawMoment ν) n := by
  have hterm : ∀ n, n ≤ q → ∀ i ∈ Finset.range (n + 1),
      Integrable (fun p : ℝ × ℝ => p.1 ^ i * p.2 ^ (n - i) * (n.choose i : ℝ)) (μ.prod ν) := by
    intro n hn i hi
    have := Finset.mem_range.mp hi
    exact ((hμ i (by omega)).mul_prod (hν (n - i) (by omega))).mul_const _
  have hint : ∀ n, n ≤ q → Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ n) (μ.prod ν) := by
    intro n hn
    simp only [add_pow]
    exact integrable_finsetSum _ (hterm n hn)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun x : ℝ => x ^ n)
      (Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)) := fun n => by fun_prop
  constructor
  · intro n hn
    unfold independentSum
    rw [integrable_map_measure (hmeas n) (by fun_prop)]
    exact hint n hn
  · intro n hn
    rw [rawMoment_eq]
    unfold independentSum
    rw [integral_map (by fun_prop) (hmeas n)]
    simp only [add_pow]
    rw [integral_finsetSum _ (hterm n hn)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_prod_mul (fun x : ℝ => x ^ i) (fun y : ℝ => y ^ (n - i)),
      rawMoment_eq, rawMoment_eq]
    ring

lemma cumulant_sum (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (q : ℕ)
    (hμ : FiniteMoments μ q) (hν : FiniteMoments ν q) (j : ℕ) (hj : 1 ≤ j) (hjq : j ≤ q) :
    cumulant (independentSum μ ν) j = cumulant μ j + cumulant ν j := by
  unfold cumulant
  rw [cum_congr (rawMoment (independentSum μ ν)) (binConv (rawMoment μ) (rawMoment ν)) j
    (fun i _ hi => (finite_sum μ ν q hμ hν).2 i (le_trans hi hjq))]
  exact cum_add _ _ (rawMoment_zero μ) (rawMoment_zero ν) j hj

lemma rawMoment_scaled (c : ℝ) (μ : Measure ℝ) (n : ℕ) :
    rawMoment (scaledLaw c μ) n = c ^ n * rawMoment μ n := by
  rw [rawMoment_eq, rawMoment_eq]
  unfold scaledLaw
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul]

lemma cumulant_scaled (c : ℝ) (μ : Measure ℝ) (j : ℕ) (hj : 1 ≤ j) :
    cumulant (scaledLaw c μ) j = c ^ j * cumulant μ j := by
  unfold cumulant
  rw [show rawMoment (scaledLaw c μ) = fun i => c ^ i * rawMoment μ i from
    funext (rawMoment_scaled c μ)]
  exact cum_scale _ c j hj

end MatrixSenseRank.Testing.Dev.Cum
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Nat Topology

namespace MatrixSenseRank.Testing.Dev.Fact20

open MatrixSenseRank.Testing.Dev.Cum

lemma interior_zero (μ : Measure ℝ) (r : ℝ) (h : MGFNeighborhood μ r) :
    (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 h.1) fun t ht => ?_
  rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
  exact h.2 t ht

lemma finite_all (μ : Measure ℝ) (r : ℝ) (h : MGFNeighborhood μ r) (q : ℕ) : FiniteMoments μ q :=
  fun j _ => integrable_pow_of_mem_interior_integrableExpSet (interior_zero μ r h) j

lemma cum_eq_deriv (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) (h : MGFNeighborhood μ r)
    (j : ℕ) (hj : 1 ≤ j) : cumulant μ j = iteratedDeriv j (cgf id μ) 0 := by
  have h0 := interior_zero μ r h
  have hμ : μ ≠ 0 := IsProbabilityMeasure.ne_zero μ
  set M := mgf id μ with hM
  set L := cgf id μ with hL
  have hMa : AnalyticAt ℝ M 0 := analyticAt_mgf h0
  have hLa : AnalyticAt ℝ L 0 := analyticAt_cgf h0
  have hd : deriv M =ᶠ[𝓝 0] deriv L * M := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ interior (integrableExpSet id μ) :=
      isOpen_interior.mem_nhds h0
    filter_upwards [hev] with t ht
    have hpos : 0 < M t := mgf_pos' hμ (interior_subset (s := integrableExpSet id μ) ht)
    have hdM : DifferentiableAt ℝ M t := (analyticAt_mgf ht).differentiableAt
    have : deriv L t = deriv M t / M t := by
      have hLM : L = fun s => Real.log (M s) := rfl
      rw [hLM]
      exact deriv.log hdM hpos.ne'
    rw [Pi.mul_apply, this, div_mul_cancel₀ _ hpos.ne']
  have hm : ∀ n, iteratedDeriv n M 0 = rawMoment μ n := by
    intro n
    rw [hM, iteratedDeriv_mgf_zero h0, rawMoment_eq]
    rfl
  have hrec : ∀ n, rawMoment μ (n + 1) = ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * iteratedDeriv (i + 1) L 0 * rawMoment μ (n - i) := by
    intro n
    rw [← hm, iteratedDeriv_succ', (hd.iteratedDeriv_eq n),
      iteratedDeriv_mul (hLa.deriv.contDiffAt) (hMa.contDiffAt)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← iteratedDeriv_succ', hm]
  have key : ∀ j, 1 ≤ j → cumulantPolynomial (rawMoment μ) j = iteratedDeriv j L 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      have h1 := recursion (rawMoment μ) (rawMoment_zero μ) n
      rw [hrec n, Finset.sum_range_succ, Finset.sum_range_succ] at h1
      have h2 : ∑ i ∈ Finset.range n,
            (n.choose i : ℝ) * iteratedDeriv (i + 1) L 0 * rawMoment μ (n - i)
          = ∑ i ∈ Finset.range n,
            (n.choose i : ℝ) * cumulantPolynomial (rawMoment μ) (i + 1) * rawMoment μ (n - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [ih (i + 1) (by omega) (by omega)]
      rw [h2, Nat.choose_self, Nat.sub_self, rawMoment_zero] at h1
      push_cast at h1
      linarith
  exact key j hj

lemma series (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) (h : MGFNeighborhood μ r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ t : ℝ, |t| < ρ →
        HasSum (fun j : ℕ => cumulant μ (j + 1) * t ^ (j + 1) /
          ((j + 1).factorial : ℝ)) (Real.log (mgfValue μ t)) := by
  have hLa : AnalyticAt ℝ (cgf id μ) 0 := analyticAt_cgf (interior_zero μ r h)
  have hp := hasFPowerSeriesAt_iff.mp hLa.hasFPowerSeriesAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨min ε r, lt_min hε h.1, min_le_right _ _, fun t ht => ?_⟩
  have h1 := hball (y := t) (by rw [Real.dist_0_eq_abs]; exact lt_of_lt_of_le ht (min_le_left _ _))
  simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul] at h1
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, pow_zero, iteratedDeriv_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_mul, cgf_zero, sub_zero] at h2
  have : Real.log (mgfValue μ t) = cgf id μ t := rfl
  rw [this]
  refine h2.congr_fun fun j => ?_
  rw [cum_eq_deriv μ r h (j + 1) (by omega)]
  ring

lemma pn_nbhd : MGFNeighborhood productNormal 1 :=
  ⟨one_pos, fun t ht => (fact_19.2.2 t ht).1⟩

instance pn_prob : IsProbabilityMeasure productNormal :=
  Measure.isProbabilityMeasure_map (by fun_prop)

noncomputable def pc (m : ℕ) : ℝ := if Even m then 1 / (m : ℝ) else 0

lemma pn_hasSum (t : ℝ) (ht : |t| < 1) :
    HasSum (fun m => t ^ m * pc m) (cgf id productNormal t) := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) ht (by norm_num)
  have hpos : 0 < 1 - t ^ 2 := by
    have := (abs_lt.mp ht2).2; linarith
  have hL : cgf id productNormal t = -Real.log (1 - t ^ 2) / 2 := by
    have h : mgf id productNormal t = (Real.sqrt (1 - t ^ 2))⁻¹ := (fact_19.2.2 t ht).2
    rw [cgf, h, Real.log_inv, Real.log_sqrt hpos.le]
    ring
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one ht2).div_const 2
  rw [← hL] at hs
  have hg : Function.Injective (fun n : ℕ => 2 * (n + 1)) := fun a b h => by
    simp only at h; omega
  refine (hg.hasSum_iff ?_).mp (hs.congr_fun fun n => ?_)
  · intro m hm
    unfold pc
    split_ifs with he
    · rcases he with ⟨a, ha⟩
      cases a with
      | zero => subst ha; simp
      | succ a => exact absurd ⟨a, by simp only; omega⟩ hm
    · simp
  · have he : Even (2 * (n + 1)) := even_two_mul _
    simp only [Function.comp, pc, if_pos he, ← pow_mul]
    push_cast
    field_simp

lemma pn_deriv (m : ℕ) : iteratedDeriv m (cgf id productNormal) 0 = (m ! : ℝ) * pc m := by
  have hLa : AnalyticAt ℝ (cgf id productNormal) 0 := analyticAt_cgf (interior_zero _ 1 pn_nbhd)
  have h2 : HasFPowerSeriesAt (cgf id productNormal)
      (FormalMultilinearSeries.ofScalars ℝ pc) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun t ht => ?_⟩
    rw [Real.dist_0_eq_abs] at ht
    simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul]
    exact pn_hasSum t ht
  have h3 := hLa.hasFPowerSeriesAt.eq_formalMultilinearSeries h2
  have h4 := congrArg (fun p => FormalMultilinearSeries.coeff p m) h3
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h4
  have : (m ! : ℝ) ≠ 0 := by positivity
  rw [← h4]
  field_simp

lemma pn_even (j : ℕ) (hj : 1 ≤ j) :
    cumulant productNormal (2 * j) = ((2 * j - 1).factorial : ℝ) := by
  rw [cum_eq_deriv _ 1 pn_nbhd _ (by omega), pn_deriv, pc, if_pos (even_two_mul j)]
  obtain ⟨n, hn⟩ : ∃ n, 2 * j = n + 1 := ⟨2 * j - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma pn_odd (j : ℕ) : cumulant productNormal (2 * j + 1) = 0 := by
  rw [cum_eq_deriv _ 1 pn_nbhd _ (by omega), pn_deriv, pc,
    if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)), mul_zero]

end MatrixSenseRank.Testing.Dev.Fact20

namespace MatrixSenseRank.Testing

open MatrixSenseRank.Testing.Dev.Cum MatrixSenseRank.Testing.Dev.Fact20

theorem chk_fact_20 :
    (∀ (μ : Measure ℝ), IsProbabilityMeasure μ → ∀ r : ℝ, MGFNeighborhood μ r →
      (∀ q : ℕ, FiniteMoments μ q) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ t : ℝ, |t| < ρ →
        HasSum (fun j : ℕ => cumulant μ (j + 1) * t ^ (j + 1) /
          ((j + 1).factorial : ℝ)) (Real.log (mgfValue μ t))) ∧
    (∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∃ r : ℝ, MGFNeighborhood μ r) → (∃ r : ℝ, MGFNeighborhood ν r) →
      ∀ j : ℕ, 1 ≤ j → cumulant (independentSum μ ν) j = cumulant μ j + cumulant ν j) ∧
    (∀ (μ : Measure ℝ), IsProbabilityMeasure μ → (∃ r : ℝ, MGFNeighborhood μ r) →
      ∀ (c : ℝ) (j : ℕ), 1 ≤ j → cumulant (scaledLaw c μ) j = c ^ j * cumulant μ j) ∧
    (∀ (μ ν : Measure ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      (∃ r : ℝ, MGFNeighborhood μ r) → (∃ r : ℝ, MGFNeighborhood ν r) →
      ∀ ℓ : ℕ,
        (∀ j : ℕ, 1 ≤ j → j ≤ ℓ → rawMoment μ j = rawMoment ν j) ↔
        (∀ j : ℕ, 1 ≤ j → j ≤ ℓ → cumulant μ j = cumulant ν j)) ∧
    (∀ j : ℕ, 1 ≤ j → cumulant productNormal (2 * j) = ((2 * j - 1).factorial : ℝ)) ∧
    (∀ j : ℕ, cumulant productNormal (2 * j + 1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, pn_even, pn_odd⟩
  · intro μ _ r h
    exact ⟨finite_all μ r h, series μ r h⟩
  · rintro μ ν _ _ ⟨r, hr⟩ ⟨s, hs⟩ j hj
    exact cumulant_sum μ ν j (finite_all μ r hr j) (finite_all ν s hs j) j hj le_rfl
  · intro μ _ _ c j hj
    exact cumulant_scaled c μ j hj
  · intro μ ν _ _ _ _ l
    constructor
    · intro h j _ hjl
      exact cum_congr _ _ j fun i hi hij => h i hi (le_trans hij hjl)
    · intro h j _ hjl
      exact moments_of_cum _ _ (rawMoment_zero μ) (rawMoment_zero ν) l h j hjl

end MatrixSenseRank.Testing

end

theorem solution : type_of% @MatrixSenseRank.Testing.chk_fact_20 := @MatrixSenseRank.Testing.chk_fact_20
