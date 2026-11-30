-- Prove2me | solution 1 for OnlineRealSampling.Exact.proposition_5_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:41.589156+00:00
-- url     : https://prove2.me/submissions/b0c6604e-5679-4500-851e-32b586c03e59

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_cf.hex_d1.Thm_OnlineRealSampling_Exact_proposition_3_1
import Theorems.hex_fa.hex_eb.Thm_OnlineRealSampling_Exact_proposition_5_3
import Theorems.hex_e7.hex_b2.Thm_OnlineRealSampling_Exact_proposition_5_5
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F17Prob

def DetBound : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ O : CDFOracle, O.Valid → ∀ Z M Δ : ℕ, Z < M →
    ∀ (ω : ℕ → Bool) (out : SampleOut), sampleRun w O.toOracleAccess Z M Δ ω = some out →
    (∃ c1 : Config ISState, (intervalSample w).run O.toOracleAccess w ω (ISState.init Z M) = some c1 ∧
        c1.st.lo = out.X ∧ c1.st.t = out.tFinal) ∧
    ∃ j : ℕ, (j = 0 ∨ (2:ℝ) ^ j * pmf O.F out.X < 8) ∧
      out.usage.space ≤ 50 * (out.tFinal + Nat.size M + Nat.size Δ + Nat.size out.X + j + 4)

lemma F_le_one {O : CDFOracle} (hO : O.Valid) (x : ℕ) : O.F x ≤ 1 :=
  hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one x

lemma pmf_le_one {O : CDFOracle} (hO : O.Valid) (x : ℕ) : pmf O.F x ≤ 1 := by
  have h1 := F_le_one hO x
  unfold pmf cdfPrev
  split_ifs with h
  · linarith
  · have := hO.cdf.mono (Nat.zero_le (x - 1)); have := hO.cdf.nonneg_zero; linarith

lemma slog_ge_one (x : ℝ) : 1 ≤ slog x := by
  unfold slog
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact le_max_right _ _

lemma slog_ge_log {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : Real.log y ≤ slog z := by
  unfold slog
  exact Real.log_le_log hy (le_trans hyz (le_max_left _ _))

lemma log2_gt : (0.69:ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9

lemma size_le_log (n : ℕ) : (Nat.size n : ℝ) ≤ 1.5 * Real.log n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : 1 ≤ Nat.size n := Nat.size_pos.2 hn
    have hk2 : 2 ^ (Nat.size n - 1) ≤ n := by
      by_contra h
      have := Nat.size_le.2 (not_le.1 h)
      omega
    have e : (Nat.size n : ℝ) = ((Nat.size n - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.size n = (Nat.size n - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have h1 : ((2:ℝ) ^ (Nat.size n - 1)) ≤ n := by exact_mod_cast hk2
    have h2 : ((Nat.size n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h3 := log2_gt
    have hk0 : (0:ℝ) ≤ ((Nat.size n - 1 : ℕ) : ℝ) := by positivity
    have h4 : ((Nat.size n - 1 : ℕ) : ℝ) * 0.69 ≤ ((Nat.size n - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h3.le hk0
    rw [e]; nlinarith

lemma j_le (j : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (h : j = 0 ∨ (2:ℝ) ^ j * p < 8) :
    (j : ℝ) ≤ 3 + 1.5 * Real.log (1 / p) := by
  have hL : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  rcases h with h | h
  · subst h; push_cast; linarith
  · have h1 : Real.log ((2:ℝ) ^ j * p) < Real.log 8 := Real.log_lt_log (by positivity) h
    rw [Real.log_mul (by positivity) hp.ne', Real.log_pow] at h1
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hi : Real.log (1 / p) = - Real.log p := by rw [one_div, Real.log_inv]
    rw [h8] at h1
    have h3 := log2_gt
    by_cases hj3 : (j:ℝ) ≤ 3
    · linarith
    · have : ((j:ℝ) - 3) * 0.69 ≤ ((j:ℝ) - 3) * Real.log 2 :=
        mul_le_mul_of_nonneg_left h3.le (by linarith)
      nlinarith

lemma real_bound (t M Δ x j : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hM : 1 ≤ M) (hMΔ : M ≤ Δ)
    (hj : j = 0 ∨ (2:ℝ) ^ j * p < 8) :
    ((50 * (t + Nat.size M + Nat.size Δ + Nat.size x + j + 4) : ℕ) : ℝ) ≤
      50 * t + 800 * slog (x + Δ / p) := by
  have hS1 : 1 ≤ slog (x + Δ / p) := slog_ge_one _
  have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast hM.trans hMΔ
  have hΔp : (Δ:ℝ) ≤ Δ / p := le_div_self (by linarith) hp hp1
  have hx0 : (0:ℝ) ≤ x := by positivity
  have hΔp0 : (0:ℝ) ≤ Δ / p := by positivity
  have lΔ : Real.log Δ ≤ slog (x + Δ / p) := slog_ge_log (by linarith) (by linarith)
  have lx : Real.log x ≤ slog (x + Δ / p) := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp only [Nat.cast_zero, Real.log_zero]; linarith
    · exact slog_ge_log (by exact_mod_cast h) (by linarith)
  have lp : Real.log (1 / p) ≤ slog (x + Δ / p) := slog_ge_log (by positivity) (by
      have : 1 / p ≤ Δ / p := div_le_div_of_nonneg_right hΔ1 hp.le
      linarith)
  have sM : (Nat.size M : ℝ) ≤ Nat.size Δ := by exact_mod_cast Nat.size_le_size hMΔ
  have sΔ := size_le_log Δ
  have sx := size_le_log x
  have sj := j_le j p hp hp1 hj
  push_cast
  linarith

instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp [fairBit]
  exact ENNReal.inv_two_add_inv_two

instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

lemma step_z_lt (m : ℕ) : ∀ᵐ p ∂(stepMeasure m), p.1 < m := by
  rw [ae_iff]
  unfold stepMeasure
  have : {a : ℕ × (ℕ → Bool) | ¬ a.1 < m} = {z : ℕ | m ≤ z} ×ˢ Set.univ := by
    ext p; simp
  rw [this, Measure.prod_prod]
  unfold uniformNat
  simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_zero, mul_zero, zero_mul]
  intro z hz
  simp only [Finset.mem_range] at hz
  rw [Measure.dirac_apply]
  simp [Set.indicator, show ¬ m ≤ z by omega]

lemma setLIntegral_le_of_le_on {α : Type*} [MeasurableSpace α] (μ : Measure α) (A N : Set α)
    (hN : μ N = 0) (f h : α → ℝ≥0∞) (hh : Measurable h) (hfh : ∀ x ∈ A, x ∉ N → f x ≤ h x) :
    ∫⁻ x in A, f x ∂μ ≤ ∫⁻ x in A, h x ∂μ := by
  obtain ⟨g, hg, hgf, heq⟩ := exists_measurable_le_lintegral_eq (μ.restrict A) f
  rw [heq]
  apply lintegral_mono_ae
  have hm : MeasurableSet {x | ¬ g x ≤ h x} := (measurableSet_le hg hh).compl
  rw [ae_iff, Measure.restrict_apply hm]
  apply measure_mono_null _ hN
  intro x ⟨hx1, hx2⟩
  by_contra hxN
  exact hx1 ((hgf x).trans (hfh x hx2 hxN))

theorem main_of_det (hD : DetBound) :
    ∃ c K K' : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ O : CDFOracle, O.Valid → ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ →
      ∀ x : ℕ, 0 < pmf O.F x →
        (∀ l : ℝ, 1 ≤ l →
          stepMeasure M {p | p ∈ sampleEvent w O.toOracleAccess M Δ x ∧
              ENNReal.ofReal (c * (slog (x + Δ / pmf O.F x) + l)) ≤
                sampleRes w O.toOracleAccess M Δ Usage.space p} ≤
            ENNReal.ofReal (K * (2 : ℝ) ^ (-l)) *
              stepMeasure M (sampleEvent w O.toOracleAccess M Δ x)) ∧
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.space p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K' * slog (x + Δ / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
  refine ⟨900, 12, 1600, ?_⟩
  intro w hw O hO M Δ hM hMΔ x hx
  have hp1 : pmf O.F x ≤ 1 := pmf_le_one hO x
  have hS1 : 1 ≤ slog (x + Δ / pmf O.F x) := slog_ge_one _
  have hN0 : stepMeasure M {q : ℕ × (ℕ → Bool) | ¬ q.1 < M} = 0 := ae_iff.1 (step_z_lt M)
  have hE : stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) = ENNReal.ofReal (pmf O.F x) :=
    (Aux.sample_law w O hO M Δ hM).2 x
  have hI : stepMeasure M (isEvent w O.toOracleAccess M x) = ENNReal.ofReal (pmf O.F x) :=
    (proposition_5_3 w O hO M hM).2.1 x
  have hT : ∀ k : ℕ, stepMeasure M {q | ∃ c : Config ISState,
      intervalSampleOn w O.toOracleAccess M q = some c ∧ c.st.lo = x ∧ k < c.st.t} ≤
      ENNReal.ofReal (6 / (2 ^ k * pmf O.F x)) * ENNReal.ofReal (pmf O.F x) := fun k => by
    rw [← hI]; exact proposition_5_5 w O hO M hM x hx k
  have hTI : ∀ k : ℕ, stepMeasure M {q | ∃ c : Config ISState,
      intervalSampleOn w O.toOracleAccess M q = some c ∧ c.st.lo = x ∧ k < c.st.t} ≤
      ENNReal.ofReal (pmf O.F x) := fun k => by
    rw [← hI]; apply measure_mono; rintro q ⟨c, h1, h2, -⟩; exact ⟨c, h1, h2⟩
  have key : ∀ q ∈ sampleEvent w O.toOracleAccess M Δ x, q ∉ {q : ℕ × (ℕ → Bool) | ¬ q.1 < M} →
      ∃ out : SampleOut, sampleRes w O.toOracleAccess M Δ Usage.space q = (out.usage.space : ℝ≥0∞) ∧
      (out.usage.space : ℝ) ≤ 50 * out.tFinal + 800 * slog (x + Δ / pmf O.F x) ∧
      ∀ k, k < out.tFinal → q ∈ {q | ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M q = some c ∧ c.st.lo = x ∧ k < c.st.t} := by
    rintro q ⟨out, hout, hX⟩ hq
    have hq' : q.1 < M := by simpa using hq
    obtain ⟨⟨c1, hc1, hlo, ht⟩, j, hj, hsp⟩ := hD w hw O hO q.1 M Δ hq' q.2 out hout
    refine ⟨out, by simp [sampleRes, hout], ?_, ?_⟩
    · rw [hX] at hj hsp
      have := real_bound out.tFinal M Δ x j (pmf O.F x) hx hp1 hM hMΔ hj
      calc (out.usage.space : ℝ)
          ≤ ((50 * (out.tFinal + Nat.size M + Nat.size Δ + Nat.size x + j + 4) : ℕ) : ℝ) := by
            exact_mod_cast hsp
        _ ≤ _ := this
    · intro k hk
      exact ⟨c1, hc1, hlo.trans hX, ht ▸ hk⟩
  have hlg0 : 0 ≤ lg (1 / pmf O.F x) :=
    Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hx]; linarith)
  have hlgS : lg (1 / pmf O.F x) ≤ 1.5 * slog (x + Δ / pmf O.F x) := by
    have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast hM.trans hMΔ
    have lp : Real.log (1 / pmf O.F x) ≤ slog (x + Δ / pmf O.F x) :=
      slog_ge_log (by positivity) (by
        have : 1 / pmf O.F x ≤ Δ / pmf O.F x := div_le_div_of_nonneg_right hΔ1 hx.le
        have : (0:ℝ) ≤ x := by positivity
        linarith)
    have hL : 0 ≤ Real.log (1 / pmf O.F x) :=
      Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
    unfold lg Real.logb
    have h3 := log2_gt
    rw [div_le_iff₀ (by linarith)]
    have : Real.log (1 / pmf O.F x) * 0.69 ≤ Real.log (1 / pmf O.F x) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h3.le hL
    nlinarith
  have h2n : 1 / pmf O.F x ≤ (2:ℝ) ^ ⌈lg (1 / pmf O.F x)⌉₊ := by
    have e : (2:ℝ) ^ (lg (1 / pmf O.F x)) = 1 / pmf O.F x :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    calc 1 / pmf O.F x = (2:ℝ) ^ (lg (1 / pmf O.F x)) := e.symm
      _ ≤ (2:ℝ) ^ ((⌈lg (1 / pmf O.F x)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = _ := Real.rpow_natCast _ _
  have h2n' : 1 ≤ (2:ℝ) ^ ⌈lg (1 / pmf O.F x)⌉₊ * pmf O.F x := by
    rw [div_le_iff₀ hx] at h2n; linarith
  refine ⟨fun l hl => ?_, ?_⟩
  · have hn0 : (⌈lg (1 / pmf O.F x)⌉₊ : ℝ) < lg (1 / pmf O.F x) + 1 := Nat.ceil_lt_add_one hlg0
    have hm : (⌊l⌋₊ : ℝ) ≤ l := Nat.floor_le (by linarith)
    have hsub : {q | q ∈ sampleEvent w O.toOracleAccess M Δ x ∧
        ENNReal.ofReal (900 * (slog (x + Δ / pmf O.F x) + l)) ≤
          sampleRes w O.toOracleAccess M Δ Usage.space q} ⊆
        {q | ∃ c : Config ISState, intervalSampleOn w O.toOracleAccess M q = some c ∧
          c.st.lo = x ∧ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) < c.st.t} ∪
        {q : ℕ × (ℕ → Bool) | ¬ q.1 < M} := by
      rintro q ⟨hqE, hq⟩
      by_cases hqN : q ∈ {q : ℕ × (ℕ → Bool) | ¬ q.1 < M}
      · exact Or.inr hqN
      · left
        obtain ⟨out, hres, hb, hTk⟩ := key q hqE hqN
        apply hTk
        rw [hres, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hq
        have : ((⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊ : ℕ) : ℝ) < out.tFinal := by push_cast; linarith
        exact_mod_cast this
    have h2m : (2:ℝ) ^ (l - 1) ≤ 2 ^ ⌊l⌋₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have := Nat.lt_floor_add_one l; linarith)
    have hprod : (2:ℝ) ^ (l - 1) ≤ 2 ^ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) * pmf O.F x := by
      rw [pow_add]
      calc (2:ℝ) ^ (l - 1) ≤ 2 ^ ⌊l⌋₊ := h2m
        _ ≤ 2 ^ ⌊l⌋₊ * (2 ^ ⌈lg (1 / pmf O.F x)⌉₊ * pmf O.F x) :=
            le_mul_of_one_le_right (by positivity) h2n'
        _ = _ := by ring
    have hreal : 6 / (2 ^ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) * pmf O.F x) ≤ 12 * (2:ℝ) ^ (-l) := by
      have e1 : (2:ℝ) ^ (l - 1) = 2 ^ l / 2 := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      have e2 : (2:ℝ) ^ (-l) = (2 ^ l)⁻¹ := Real.rpow_neg (by norm_num) l
      have hpos : (0:ℝ) < 2 ^ (l - 1) := by positivity
      calc 6 / (2 ^ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) * pmf O.F x) ≤ 6 / 2 ^ (l - 1) :=
            div_le_div_of_nonneg_left (by norm_num) hpos hprod
        _ = 12 * (2:ℝ) ^ (-l) := by rw [e1, e2]; field_simp; ring
    calc _ ≤ stepMeasure M ({q | ∃ c : Config ISState, intervalSampleOn w O.toOracleAccess M q = some c ∧
          c.st.lo = x ∧ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) < c.st.t} ∪
          {q : ℕ × (ℕ → Bool) | ¬ q.1 < M}) := measure_mono hsub
      _ ≤ stepMeasure M {q | ∃ c : Config ISState, intervalSampleOn w O.toOracleAccess M q = some c ∧
          c.st.lo = x ∧ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) < c.st.t} +
          stepMeasure M {q : ℕ × (ℕ → Bool) | ¬ q.1 < M} := measure_union_le _ _
      _ = stepMeasure M {q | ∃ c : Config ISState, intervalSampleOn w O.toOracleAccess M q = some c ∧
          c.st.lo = x ∧ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) < c.st.t} := by rw [hN0, add_zero]
      _ ≤ ENNReal.ofReal (6 / (2 ^ (⌈lg (1 / pmf O.F x)⌉₊ + ⌊l⌋₊) * pmf O.F x)) *
          ENNReal.ofReal (pmf O.F x) := hT _
      _ ≤ ENNReal.ofReal (12 * (2:ℝ) ^ (-l)) *
          stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
        rw [hE]; gcongr
  · -- expectation
    set T : ℕ → Set (ℕ × (ℕ → Bool)) := fun k => {q | ∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M q = some c ∧ c.st.lo = x ∧ k < c.st.t} with hTdef
    have hmeas : Measurable (fun q : ℕ × (ℕ → Bool) => ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) +
        ∑' k, (toMeasurable (stepMeasure M) (T k)).indicator (fun _ => ENNReal.ofReal 50) q) :=
      measurable_const.add (Measurable.ennreal_tsum fun k =>
        measurable_const.indicator (measurableSet_toMeasurable _ _))
    have hle : ∀ q ∈ sampleEvent w O.toOracleAccess M Δ x, q ∉ {q : ℕ × (ℕ → Bool) | ¬ q.1 < M} →
        sampleRes w O.toOracleAccess M Δ Usage.space q ≤
          ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) +
            ∑' k, (toMeasurable (stepMeasure M) (T k)).indicator (fun _ => ENNReal.ofReal 50) q := by
      intro q hqE hqN
      obtain ⟨out, hres, hb, hTk⟩ := key q hqE hqN
      rw [hres]
      have hsum : ENNReal.ofReal (50 * out.tFinal) ≤
          ∑' k, (toMeasurable (stepMeasure M) (T k)).indicator (fun _ => ENNReal.ofReal 50) q := by
        calc ENNReal.ofReal (50 * out.tFinal)
            = ∑ k ∈ Finset.range out.tFinal,
                (toMeasurable (stepMeasure M) (T k)).indicator (fun _ => ENNReal.ofReal 50) q := by
              rw [Finset.sum_congr rfl (fun k hk => Set.indicator_of_mem
                (subset_toMeasurable _ _ (hTk k (Finset.mem_range.1 hk))) _)]
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]
          _ ≤ _ := ENNReal.sum_le_tsum _
      calc (out.usage.space : ℝ≥0∞) = ENNReal.ofReal (out.usage.space : ℝ) :=
            (ENNReal.ofReal_natCast _).symm
        _ ≤ ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x) + 50 * out.tFinal) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) + ENNReal.ofReal (50 * out.tFinal) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ ≤ _ := add_le_add le_rfl hsum
    have hsumT : ∑' k, stepMeasure M (T k) ≤
        ENNReal.ofReal ((⌈lg (1 / pmf O.F x)⌉₊ + 12) * pmf O.F x) := by
      rw [← Summable.sum_add_tsum_nat_add' (f := fun k => stepMeasure M (T k))
        (k := ⌈lg (1 / pmf O.F x)⌉₊) ENNReal.summable]
      have h1 : ∑ i ∈ Finset.range ⌈lg (1 / pmf O.F x)⌉₊, stepMeasure M (T i) ≤
          ⌈lg (1 / pmf O.F x)⌉₊ * ENNReal.ofReal (pmf O.F x) := by
        calc _ ≤ ∑ i ∈ Finset.range ⌈lg (1 / pmf O.F x)⌉₊, ENNReal.ofReal (pmf O.F x) :=
              Finset.sum_le_sum (fun i _ => hTI i)
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : ∑' i, stepMeasure M (T (i + ⌈lg (1 / pmf O.F x)⌉₊)) ≤
          ∑' i : ℕ, ENNReal.ofReal (6 * pmf O.F x * (1 / 2) ^ i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        refine (hT _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [pow_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have e : (6 * pmf O.F x * (1 / 2) ^ i) * (2 ^ i * 2 ^ ⌈lg (1 / pmf O.F x)⌉₊ * pmf O.F x) =
            6 * pmf O.F x * (2 ^ ⌈lg (1 / pmf O.F x)⌉₊ * pmf O.F x) := by
          have h12 : ((1:ℝ) / 2) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
          linear_combination (6 * pmf O.F x * (2 ^ ⌈lg (1 / pmf O.F x)⌉₊ * pmf O.F x)) * h12
        rw [e]
        have : (0:ℝ) ≤ 6 * pmf O.F x := by positivity
        nlinarith
      have h3 : ∑' i : ℕ, ENNReal.ofReal (6 * pmf O.F x * (1 / 2) ^ i) =
          ENNReal.ofReal (12 * pmf O.F x) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
          (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
        ring_nf
      calc _ ≤ ⌈lg (1 / pmf O.F x)⌉₊ * ENNReal.ofReal (pmf O.F x) + ENNReal.ofReal (12 * pmf O.F x) :=
            add_le_add h1 (h2.trans h3.le)
        _ = _ := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
    have hn0 : (⌈lg (1 / pmf O.F x)⌉₊ : ℝ) < lg (1 / pmf O.F x) + 1 := Nat.ceil_lt_add_one hlg0
    calc ∫⁻ q in sampleEvent w O.toOracleAccess M Δ x,
          sampleRes w O.toOracleAccess M Δ Usage.space q ∂(stepMeasure M)
        ≤ ∫⁻ q in sampleEvent w O.toOracleAccess M Δ x,
          (ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) +
            ∑' k, (toMeasurable (stepMeasure M) (T k)).indicator (fun _ => ENNReal.ofReal 50) q)
            ∂(stepMeasure M) :=
          setLIntegral_le_of_le_on _ _ _ hN0 _ _ hmeas hle
      _ = ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) +
          ∑' k, ENNReal.ofReal 50 * stepMeasure M
            (toMeasurable (stepMeasure M) (T k) ∩ sampleEvent w O.toOracleAccess M Δ x) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const,
            lintegral_tsum (fun k => (measurable_const.indicator
              (measurableSet_toMeasurable _ _)).aemeasurable)]
          congr 1
          congr 1
          ext k
          rw [lintegral_indicator_const (measurableSet_toMeasurable _ _),
            Measure.restrict_apply (measurableSet_toMeasurable _ _)]
      _ ≤ ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) * ENNReal.ofReal (pmf O.F x) +
          ∑' k, ENNReal.ofReal 50 * stepMeasure M (T k) := by
          rw [hE]
          refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
          exact mul_le_mul_of_nonneg_left ((measure_mono Set.inter_subset_left).trans
            (measure_toMeasurable (T k)).le) bot_le
      _ ≤ ENNReal.ofReal (800 * slog (x + Δ / pmf O.F x)) * ENNReal.ofReal (pmf O.F x) +
          ENNReal.ofReal 50 * ENNReal.ofReal ((⌈lg (1 / pmf O.F x)⌉₊ + 12) * pmf O.F x) := by
          rw [ENNReal.tsum_mul_left]
          gcongr
      _ ≤ ENNReal.ofReal (1600 * slog (x + Δ / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
          rw [hE, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : (⌈lg (1 / pmf O.F x)⌉₊ + 12 : ℝ) ≤ 14.5 * slog (x + Δ / pmf O.F x) := by linarith
          nlinarith

end F17Prob

namespace F17Space

/-! ## Generic invariant lemma for the storage of a machine run -/

def StepOf {σ : Type} (A : Machine σ) (O : OracleAccess) (s : σ) (r : Charged σ) : Prop :=
  match A.step s with
  | .halt => False
  | .compute nx => r = nx
  | .coin nx => ∃ b, r = nx b
  | .coins m nx => ∃ v, v < 2 ^ m ∧ r = nx v
  | .query x k nx => r = nx (O.φ x k)

lemma geom2_lt (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma bitsValue_lt (ω : ℕ → Bool) (start m : ℕ) : bitsValue ω start m < 2 ^ m := by
  unfold bitsValue
  calc ∑ j ∈ Finset.range m, (if ω (start + j) then 2 ^ (m - 1 - j) else 0)
      ≤ ∑ j ∈ Finset.range m, 2 ^ (m - 1 - j) :=
        Finset.sum_le_sum (fun j _ => by split_ifs <;> simp)
    _ = ∑ j ∈ Finset.range m, 2 ^ j := Finset.sum_range_reflect (fun j => 2 ^ j) m
    _ < 2 ^ m := geom2_lt m

theorem inv_space {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool)
    (J : σ → Prop) (Φ : σ → ℕ)
    (hstep : ∀ s, J s → ∀ r : Charged σ, StepOf A O s r →
      J r.val ∧ Φ s ≤ Φ r.val ∧ max (A.size s) (A.size r.val) + r.led.maxBits ≤ Φ r.val)
    (s0 : σ) (h0 : J s0) (hs0 : A.size s0 ≤ Φ s0) :
    ∀ n, J (A.iter O w ω s0 n).st ∧ (A.iter O w ω s0 n).space ≤ Φ (A.iter O w ω s0 n).st := by
  intro n
  induction n with
  | zero => exact ⟨h0, hs0⟩
  | succ n ih =>
    have hit : A.iter O w ω s0 (n + 1) = A.advance O w ω (A.iter O w ω s0 n) := by
      unfold Machine.iter; rw [Function.iterate_succ_apply']
    rw [hit]
    generalize A.iter O w ω s0 n = c at ih ⊢
    obtain ⟨hJ, hsp⟩ := ih
    have key : ∀ r, StepOf A O c.st r → ∀ bits extra calls,
        J (c.apply A r bits extra calls).st ∧
          (c.apply A r bits extra calls).space ≤ Φ (c.apply A r bits extra calls).st := by
      intro r hr bits extra calls
      obtain ⟨h1, h2, h3⟩ := hstep c.st hJ r hr
      exact ⟨h1, max_le (le_trans hsp h2) h3⟩
    unfold Machine.advance
    cases hs : A.step c.st with
    | halt => exact ⟨hJ, hsp⟩
    | compute nx => exact key nx (by simp [StepOf, hs]) _ _ _
    | coin nx => exact key _ (by simp [StepOf, hs]) _ _ _
    | coins m nx => exact key _ (by simp only [StepOf, hs]; exact ⟨_, bitsValue_lt _ _ _, rfl⟩) _ _ _
    | query x k nx => exact key _ (by simp [StepOf, hs]) _ _ _

theorem run_space {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool)
    (J : σ → Prop) (Φ : σ → ℕ)
    (hstep : ∀ s, J s → ∀ r : Charged σ, StepOf A O s r →
      J r.val ∧ Φ s ≤ Φ r.val ∧ max (A.size s) (A.size r.val) + r.led.maxBits ≤ Φ r.val)
    (s0 : σ) (h0 : J s0) (hs0 : A.size s0 ≤ Φ s0) (c : Config σ)
    (hc : A.run O w ω s0 = some c) : J c.st ∧ c.space ≤ Φ c.st := by
  unfold Machine.run at hc
  split_ifs at hc with h
  cases hc
  exact inv_space A O w ω J Φ hstep s0 h0 hs0 _

/-! ## Bit lengths -/

lemma bl_le_iff (z : ℤ) (k : ℕ) : bitLen z ≤ k ↔ z.natAbs < 2 ^ k := Nat.size_le

lemma lt_bl (z : ℤ) : z.natAbs < 2 ^ bitLen z := Nat.lt_size_self _

lemma bl_mul (a b : ℤ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  rw [bl_le_iff, Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul'' (lt_bl a) (lt_bl b)

lemma bl_add {a b : ℤ} {k : ℕ} (ha : bitLen a ≤ k) (hb : bitLen b ≤ k) : bitLen (a + b) ≤ k + 1 := by
  rw [bl_le_iff] at *
  have := Int.natAbs_add_le a b
  rw [pow_succ]; omega

lemma bl_sub {a b : ℤ} {k : ℕ} (ha : bitLen a ≤ k) (hb : bitLen b ≤ k) : bitLen (a - b) ≤ k + 1 := by
  rw [bl_le_iff] at *
  have := Int.natAbs_sub_le a b
  rw [pow_succ]; omega

lemma bl_nat (n : ℕ) : bitLen (n : ℤ) = Nat.size n := by simp [bitLen]

lemma bl_pow2 (k : ℕ) : bitLen ((2 : ℤ) ^ k) = k + 1 := by
  unfold bitLen
  rw [Int.natAbs_pow]
  simp [Nat.size_pow]

lemma bl_shl (a : ℤ) (k : ℕ) : bitLen (a * 2 ^ k) ≤ bitLen a + k + 1 := by
  have := bl_mul a (2 ^ k); rw [bl_pow2] at this; omega

lemma natAbs_fdiv_le (a b : ℤ) (hb : 1 ≤ b) : (Int.fdiv a b).natAbs ≤ a.natAbs := by
  rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by omega)), sub_zero]
  exact Int.natAbs_ediv_le_natAbs a b

lemma bl_fdiv (a b : ℤ) (hb : 1 ≤ b) : bitLen (Int.fdiv a b) ≤ bitLen a :=
  Nat.size_le_size (natAbs_fdiv_le a b hb)

lemma bl_cdiv (a b : ℤ) (hb : 1 ≤ b) : bitLen (-(Int.fdiv (-a) b)) ≤ bitLen a := by
  unfold bitLen
  rw [Int.natAbs_neg]
  have := natAbs_fdiv_le (-a) b hb
  rw [Int.natAbs_neg] at this
  exact Nat.size_le_size this

lemma size_toNat_le (z : ℤ) : Nat.size z.toNat ≤ bitLen z := by
  unfold bitLen; apply Nat.size_le_size; omega

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 (Nat.lt_two_pow_self)

lemma size_mono {m n : ℕ} (h : m ≤ n) : Nat.size m ≤ Nat.size n := Nat.size_le_size h

lemma size_two_mul (n : ℕ) : Nat.size (2 * n) ≤ Nat.size n + 1 := by
  rw [Nat.size_le, pow_succ]; have := Nat.lt_size_self n; omega

lemma size_lt_pow {n k : ℕ} (h : n < 2 ^ k) : Nat.size n ≤ k := Nat.size_le.2 h

lemma bl_one : bitLen (1 : ℤ) = 1 := by decide

lemma bl_le_of_natAbs_le {a b : ℤ} (h : a.natAbs ≤ b.natAbs) : bitLen a ≤ bitLen b :=
  Nat.size_le_size h

/-! ## Charged simp lemmas -/

@[simp] lemma bind_val {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_bits {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).led.maxBits = max x.led.maxBits (f x.val).led.maxBits := rfl
@[simp] lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
@[simp] lemma pure_bits {α : Type} (a : α) : (pure a : Charged α).led.maxBits = 0 := rfl
@[simp] lemma bigOp_val {α : Type} (v : α) (bits : List ℕ) (c : ℕ) : (bigOp v bits c).val = v := rfl
@[simp] lemma bigOp_bits {α : Type} (v : α) (bits : List ℕ) (c : ℕ) :
    (bigOp v bits c).led.maxBits = bits.foldr max 0 := rfl
@[simp] lemma mapVal_val {α β : Type} (f : α → β) (x : Charged α) : (x.mapVal f).val = f x.val := rfl
@[simp] lemma mapVal_bits {α β : Type} (f : α → β) (x : Charged α) :
    (x.mapVal f).led.maxBits = x.led.maxBits := rfl

/-! ## Oracle answers -/

lemma phi_bounds {O : CDFOracle} (hO : O.Valid) (x k : ℕ) : 0 ≤ O.φ x k ∧ O.φ x k ≤ 2 ^ k := by
  have h := hO.approx_err x k
  have hF0 : 0 ≤ O.F x := le_trans hO.cdf.nonneg_zero (hO.cdf.mono (Nat.zero_le x))
  have hF1 : O.F x ≤ 1 := hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one x
  unfold CDFOracle.approx at h
  have hk : (0:ℝ) < 2 ^ k := by positivity
  rw [abs_lt] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (O.φ x k : ℝ) < 2 ^ k + 1 := by
    have : (O.φ x k : ℝ) / 2 ^ k < 1 + 1 / 2 ^ k := by linarith
    rw [div_lt_iff₀ hk] at this
    have e : (1 + 1 / 2 ^ k) * (2:ℝ) ^ k = 2 ^ k + 1 := by field_simp
    linarith
  have e2 : (-1 : ℝ) < O.φ x k := by
    have : -(1 / 2 ^ k) < (O.φ x k : ℝ) / 2 ^ k := by linarith
    rw [lt_div_iff₀ hk] at this
    have e : -(1 / (2:ℝ) ^ k) * 2 ^ k = -1 := by field_simp
    linarith
  constructor
  · have : (-1 : ℤ) < O.φ x k := by exact_mod_cast e2
    omega
  · have : O.φ x k < (2 : ℤ) ^ k + 1 := by exact_mod_cast e1
    omega

lemma bl_phi {O : CDFOracle} (hO : O.Valid) (x k : ℕ) : bitLen (O.φ x k) ≤ k + 1 := by
  rw [bl_le_iff]
  obtain ⟨h1, h2⟩ := phi_bounds hO x k
  have : (O.φ x k).natAbs ≤ 2 ^ k := by
    have h3 : ((O.φ x k).natAbs : ℤ) ≤ (2 ^ k : ℕ) := by
      rw [Int.natAbs_of_nonneg h1]; push_cast; exact h2
    exact_mod_cast h3
  rw [pow_succ]; have : 0 < 2 ^ k := by positivity
  omega


/-! ## ApproxDivision bits -/

lemma ad_bits (w : ℕ) (a b : ℤ) (k : ℕ) :
    (approxDivision w a b k).led.maxBits ≤ max (bitLen a) (bitLen b) := by
  unfold approxDivision
  rw [bind_bits]
  simp only [bitLengthZ, bigOp_bits, bigOp_val, List.foldr]
  have hp : ∀ m : ℕ, (1:ℤ) ≤ 2 ^ m := fun m => by
    have : (0:ℤ) < 2 ^ m := by positivity
    omega
  by_cases h : bitLen b ≤ k + 1
  · simp [h]
  · simp only [h, if_false, bind_bits, shrZ, bigOp_bits, bigOp_val, List.foldr, pure_bits, max_le_iff]
    have h1 := bl_fdiv b (2 ^ (bitLen b - (k + 1))) (hp _)
    have h2 := bl_fdiv a (2 ^ (bitLen b - (k + 1))) (hp _)
    omega

/-! ## IntervalSample invariant -/

structure ISInv (Z0 M0 : ℕ) (s : ISState) : Prop where
  hZ : s.Z = Z0
  hM : s.M = M0
  hrt : s.r ≤ s.t
  hbit : s.pc = ISPC.bit → s.r < s.t
  hbs : s.bs < 2 ^ s.r
  hmid : s.mid ≤ 2 * s.lo
  hlomid : s.pc = ISPC.ask ∨ s.pc = ISPC.decide → s.lo ≤ s.mid
  hhi : ∀ h, s.hi = some h → h ≤ 2 * s.lo
  hqn : bitLen s.qn ≤ 2 * s.t + Nat.size M0 + 6
  hqd : bitLen s.qd ≤ 2 * s.t + Nat.size M0 + 6
  hans : bitLen s.ans ≤ s.t + 2

def ISU (M0 : ℕ) (s : ISState) : ℕ := s.t + Nat.size M0 + Nat.size s.lo + 3

lemma is_size_le (Z0 M0 : ℕ) (hZM : Z0 < M0) (s : ISState) (h : ISInv Z0 M0 s) :
    isSize s ≤ 8 * ISU M0 s := by
  obtain ⟨Z, M, r, t, lo, hi, qn, qd, bs, mid, ans, pc⟩ := s
  obtain ⟨hZ, hM, hrt, -, hbs, hmid, -, hhi, hqn, hqd, hans⟩ := h
  simp only at hZ hM hrt hbs hmid hhi hqn hqd hans
  subst hZ hM
  have h1 : Nat.size Z ≤ Nat.size M := size_mono hZM.le
  have h3 : Nat.size r ≤ t := (size_le_self _).trans hrt
  have h4 : Nat.size t ≤ t := size_le_self _
  have h7 : Nat.size bs ≤ t := (size_lt_pow hbs).trans hrt
  have h8 : Nat.size mid ≤ Nat.size lo + 1 := (size_mono hmid).trans (size_two_mul lo)
  unfold isSize ISU
  cases hi with
  | none => simp only [bl_nat]; omega
  | some h =>
    have h6 : Nat.size h ≤ Nat.size lo + 1 := (size_mono (hhi h rfl)).trans (size_two_mul lo)
    simp only [bl_nat]; omega

lemma ISInv_init (Z0 M0 : ℕ) : ISInv Z0 M0 (ISState.init Z0 M0) := by
  refine ⟨rfl, rfl, le_rfl, by simp [ISState.init], by simp [ISState.init], by simp [ISState.init],
    by simp [ISState.init], by simp [ISState.init], ?_, ?_, ?_⟩
  · simp [ISState.init, bitLen]
  · simp [ISState.init, bitLen]
  · simp [ISState.init, bitLen]

lemma bl_cast_eq (z : ℤ) (n : ℕ) (h : z = n) : bitLen z = Nat.size n := by rw [h, bl_nat]

lemma bl_of_lt_pow (z : ℤ) (k : ℕ) (h0 : 0 ≤ z) (h : z < 2 ^ k) : bitLen z ≤ k := by
  rw [bl_le_iff]
  have : (z.natAbs : ℤ) < (2 ^ k : ℕ) := by rw [Int.natAbs_of_nonneg h0]; push_cast; exact h
  exact_mod_cast this

lemma bl_two : bitLen (2 : ℤ) = 2 := by decide
lemma bl_four : bitLen (4 : ℤ) = 3 := by decide

lemma bl_add' (a b : ℤ) : bitLen (a + b) ≤ max (bitLen a) (bitLen b) + 1 :=
  bl_add (le_max_left _ _) (le_max_right _ _)

lemma bl_sub' (a b : ℤ) : bitLen (a - b) ≤ max (bitLen a) (bitLen b) + 1 :=
  bl_sub (le_max_left _ _) (le_max_right _ _)


lemma size_add_le (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h3 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  omega

set_option maxHeartbeats 1000000 in
lemma is_step (w : ℕ) (hw : 1 ≤ w) (O : CDFOracle) (hO : O.Valid) (Z0 M0 : ℕ) (hZM : Z0 < M0)
    (s : ISState) (hs : ISInv Z0 M0 s) (r : Charged ISState)
    (hr : StepOf (intervalSample w) O.toOracleAccess s r) :
    ISInv Z0 M0 r.val ∧ ISU M0 s ≤ ISU M0 r.val ∧ r.led.maxBits ≤ 4 * ISU M0 r.val := by
  obtain ⟨K, hK⟩ := proposition_3_1
  obtain ⟨Z, M, r0, t, lo, hi, qn, qd, bs, mid, ans, pc⟩ := s
  obtain ⟨hZ, hM, hrt, hbit, hbs, hmid, hlomid, hhi, hqn, hqd, hans⟩ := hs
  simp only at hZ hM hrt hbit hbs hmid hlomid hhi hqn hqd hans
  subst hZ hM
  have hLZ : Nat.size Z ≤ Nat.size M := size_mono hZM.le
  have hslo2 : Nat.size (2 * lo) ≤ Nat.size lo + 1 := size_two_mul lo
  cases pc with
  | done => simp [StepOf, intervalSample, isStep] at hr
  | ask =>
    simp only [StepOf, intervalSample, isStep] at hr
    subst hr
    simp only [pure_val, pure_bits]
    refine ⟨⟨rfl, rfl, hrt, by simp, hbs, hmid, ?_, hhi, hqn, hqd, ?_⟩, le_rfl, by omega⟩
    · intro _; exact hlomid (Or.inl rfl)
    · exact bl_phi hO _ _
  | head =>
    cases hi with
    | none =>
      simp only [StepOf, intervalSample, isStep] at hr
      subst hr
      simp only [mulZ, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits, List.foldr]
      have e : (2 * (lo : ℤ)).toNat = 2 * lo := by omega
      have e2 : bitLen (2 * (lo : ℤ)) = Nat.size (2 * lo) := bl_cast_eq _ _ (by push_cast; ring)
      refine ⟨⟨rfl, rfl, hrt, by simp, hbs, ?_, ?_, hhi, hqn, hqd, hans⟩, le_rfl, ?_⟩
      · simp only [e]; omega
      · intro _; simp only [e]; omega
      · simp only [ISU, bl_nat, bl_two, e2, max_le_iff]; omega
    | some h =>
      simp only [StepOf, intervalSample, isStep] at hr
      subst hr
      simp only [ltZ, addZ, shrZ, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
        List.foldr]
      have hh := hhi h rfl
      by_cases hlt : (lo : ℤ) < h
      · have e : (Int.fdiv ((lo : ℤ) + h) (2 ^ 1)).toNat = (lo + h) / 2 := by
          rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by norm_num))]; omega
        have e2 : bitLen ((lo : ℤ) + h) = Nat.size (lo + h) := bl_cast_eq _ _ (by push_cast; ring)
        have e3 : bitLen (Int.fdiv ((lo : ℤ) + h) (2 ^ 1)) ≤ Nat.size (lo + h) := by
          rw [← e2]; exact bl_fdiv _ _ (by norm_num)
        have hsh : Nat.size h ≤ Nat.size lo + 1 := (size_mono hh).trans hslo2
        have hsa := size_add_le lo h
        simp only [decide_eq_true_eq, hlt, if_true, bind_val, bind_bits, bigOp_val, bigOp_bits,
          pure_val, pure_bits, List.foldr]
        refine ⟨⟨rfl, rfl, hrt, by simp, hbs, ?_, ?_, hhi, hqn, hqd, hans⟩, le_rfl, ?_⟩
        · simp only [e]; omega
        · intro _; simp only [e]; omega
        · simp only [ISU, bl_nat, bl_one, max_le_iff]; omega
      · simp only [decide_eq_true_eq, hlt, if_false, pure_val, pure_bits, bigOp_val, bigOp_bits,
          List.foldr]
        refine ⟨⟨rfl, rfl, hrt, by simp, hbs, hmid, by simp, hhi, hqn, hqd, hans⟩, le_rfl, ?_⟩
        have hsh : Nat.size h ≤ Nat.size lo + 1 := (size_mono hh).trans hslo2
        simp only [ISU, bl_nat, max_le_iff]; omega
  | bit =>
    simp only [StepOf, intervalSample, isStep] at hr
    obtain ⟨b, rfl⟩ := hr
    have hrt' := hbit rfl
    simp only [shlZ, addZ, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
      List.foldr]
    set bb : ℤ := if b = true then 1 else 0 with hbb
    have hbb0 : 0 ≤ bb := by rw [hbb]; split_ifs <;> norm_num
    have hbb1 : bb ≤ 1 := by rw [hbb]; split_ifs <;> norm_num
    have hbs' : (bs : ℤ) * 2 ^ 1 + bb < 2 ^ (r0 + 1) := by
      have : (bs : ℤ) < 2 ^ r0 := by exact_mod_cast hbs
      rw [pow_succ]; omega
    have hbs0 : 0 ≤ (bs : ℤ) * 2 ^ 1 + bb := by positivity
    have e : ((bs : ℤ) * 2 ^ 1 + bb).toNat < 2 ^ (r0 + 1) := by
      have : (((bs : ℤ) * 2 ^ 1 + bb).toNat : ℤ) < ((2 ^ (r0 + 1) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hbs0]; push_cast; exact hbs'
      exact_mod_cast this
    have b1 : bitLen ((bs : ℤ) * 2 ^ 1 + bb) ≤ r0 + 1 := bl_of_lt_pow _ _ hbs0 hbs'
    have b2 : bitLen ((bs : ℤ) * 2 ^ 1) ≤ r0 + 2 := by
      have := bl_shl (bs : ℤ) 1; rw [bl_nat] at this; have := size_lt_pow hbs; omega
    have b3 : bitLen bb ≤ 1 := by rw [hbb]; split_ifs <;> decide
    have b4 : bitLen ((Z : ℤ) * 2 ^ (r0 + 1)) ≤ Nat.size M + r0 + 2 := by
      have := bl_shl (Z : ℤ) (r0 + 1); rw [bl_nat] at this; omega
    have b5 : bitLen ((M : ℤ) * 2 ^ (r0 + 1)) ≤ Nat.size M + r0 + 2 := by
      have := bl_shl (M : ℤ) (r0 + 1); rw [bl_nat] at this; omega
    have b6 := bl_add' ((Z : ℤ) * 2 ^ (r0 + 1)) ((bs : ℤ) * 2 ^ 1 + bb)
    have hsbs := size_lt_pow hbs
    refine ⟨⟨rfl, rfl, by simp; omega, by simp, e, hmid, by simp, hhi, ?_, ?_, ?_⟩, le_rfl, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only [ISU, bl_nat, max_le_iff]; omega
  | decide =>
    simp only [StepOf, intervalSample, isStep] at hr
    subst hr
    have hlm := hlomid (Or.inr rfl)
    have f1 : bitLen ((2:ℤ) ^ (t + 1)) = t + 2 := bl_pow2 _
    have f2 : bitLen (ans + 1) ≤ t + 3 := by have := bl_add' ans 1; rw [bl_one] at this; omega
    have f3 : bitLen ((ans + 1) * qd) ≤ 3 * t + Nat.size M + 9 := by
      have := bl_mul (ans + 1) qd; omega
    have f4 : bitLen (qn * 2 ^ (t + 1)) ≤ 3 * t + Nat.size M + 9 := by
      have := bl_mul qn (2 ^ (t + 1)); omega
    have hsm : Nat.size mid ≤ Nat.size lo + 1 := (size_mono hmid).trans hslo2
    simp only [pow2, addZ, mulZ, leZ, subZ, bitLengthZ, shlZ, bind_val, bind_bits, bigOp_val,
      bigOp_bits, pure_val, pure_bits, List.foldr, decide_eq_true_eq]
    by_cases c1 : (ans + 1) * qd ≤ qn * 2 ^ (t + 1)
    · simp only [c1, if_true, decide_true, ↓reduceIte, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
        List.foldr]
      have e : ((mid : ℤ) + 1).toNat = mid + 1 := by omega
      have e2 : bitLen ((mid : ℤ) + 1) = Nat.size (mid + 1) := bl_cast_eq _ _ (by push_cast; ring)
      have hsm1 : Nat.size (mid + 1) ≤ Nat.size lo + 2 := by
        have := size_add_le mid 1; have : Nat.size 1 = 1 := by decide
        omega
      have hlo1 : Nat.size lo ≤ Nat.size (mid + 1) := size_mono (by omega)
      refine ⟨⟨rfl, rfl, hrt, by simp, hbs, ?_, by simp, ?_, hqn, hqd, hans⟩, ?_, ?_⟩
      · simp only [e]; omega
      · intro h hh; simp only [e]; have := hhi h hh; omega
      · simp only [ISU, e]; omega
      · simp only [ISU, e, bl_nat, bl_one, e2, f1, max_le_iff]; omega
    · simp only [c1, if_false, decide_false, Bool.false_eq_true, ↓reduceIte, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
        List.foldr]
      have g1 : bitLen (4 * qd) ≤ 2 * t + Nat.size M + 9 := by
        have := bl_mul 4 qd; rw [bl_four] at this; omega
      have g2 : bitLen (qn * 2 ^ (t + 1) + 4 * qd) ≤ 3 * t + Nat.size M + 10 := by
        have := bl_add' (qn * 2 ^ (t + 1)) (4 * qd); omega
      have g3 : bitLen (ans - 1) ≤ t + 3 := by have := bl_sub' ans 1; rw [bl_one] at this; omega
      have g4 : bitLen ((ans - 1) * qd) ≤ 3 * t + Nat.size M + 9 := by
        have := bl_mul (ans - 1) qd; omega
      by_cases c2 : qn * 2 ^ (t + 1) + 4 * qd ≤ (ans - 1) * qd
      · simp only [c2, if_true, decide_true, ↓reduceIte, pure_val, pure_bits]
        refine ⟨⟨rfl, rfl, hrt, by simp, hbs, hmid, by simp, ?_, hqn, hqd, hans⟩, le_rfl, ?_⟩
        · intro h hh; cases hh; exact hmid
        · simp only [ISU, bl_nat, bl_one, bl_four, f1, max_le_iff]; omega
      · simp only [c2, if_false, decide_false, Bool.false_eq_true, ↓reduceIte, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
          List.foldr]
        by_cases c3 : bitLen (M : ℤ) ≤ t + 1
        · simp only [c3, if_true, decide_true, ↓reduceIte, pure_val, pure_bits]
          refine ⟨⟨rfl, rfl, by simp; omega, by simp; omega, hbs, hmid, by simp, hhi, ?_, ?_, ?_⟩,
            ?_, ?_⟩
          · simp only; omega
          · simp only; omega
          · simp only; omega
          · simp only [ISU]; omega
          · simp only [ISU, bl_nat, bl_one, bl_four, f1, max_le_iff]; omega
        · simp only [c3, if_false, decide_false, Bool.false_eq_true, ↓reduceIte, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
            List.foldr]
          obtain ⟨hA1, hA2, hA3, hA4, hA5, -⟩ := hK w hw Z M (t + 2) (by omega) hZM.le (by omega)
          have hadb := ad_bits w (Z : ℤ) (M : ℤ) (t + 2)
          set ab := (approxDivision w (Z : ℤ) (M : ℤ) (t + 2)).val with hab
          have k1 : bitLen ab.1 ≤ t + 3 := bl_of_lt_pow _ _ hA2 (lt_of_le_of_lt hA3 hA4)
          have k2 : bitLen ab.2 ≤ t + 3 := bl_of_lt_pow _ _ hA5.le hA4
          have k3 : bitLen (ab.1 * 2 ^ (t + 2)) ≤ 2 * t + 6 := by
            have := bl_shl ab.1 (t + 2); omega
          have k4 : bitLen (ab.2 * 2 ^ (t + 2)) ≤ 2 * t + 6 := by
            have := bl_shl ab.2 (t + 2); omega
          have k5 : bitLen (ab.1 * 2 ^ (t + 2) - ab.2) ≤ 2 * t + 7 := by
            have := bl_sub' (ab.1 * 2 ^ (t + 2)) ab.2; omega
          simp only [bl_nat] at hadb c3
          have hzm : Nat.size Z ≤ Nat.size M := size_mono hZM.le
          refine ⟨⟨rfl, rfl, by simp; omega, by simp, hbs, hmid, by simp, hhi, ?_, ?_, ?_⟩,
            ?_, ?_⟩
          · simp only; omega
          · simp only; omega
          · simp only; omega
          · simp only [ISU]; omega
          · simp only [ISU, bl_nat, bl_one, bl_four, f1, max_le_iff]; omega


/-! ## EstimatePMF and Recycle invariants -/

lemma phi_lo {O : CDFOracle} (hO : O.Valid) (x k : ℕ) : (2:ℝ) ^ k * O.F x - 1 < O.φ x k := by
  have h := hO.approx_err x k
  unfold CDFOracle.approx at h
  have hk : (0:ℝ) < 2 ^ k := by positivity
  rw [abs_lt] at h
  have h2 : O.F x - 1 / 2 ^ k < (O.φ x k : ℝ) / 2 ^ k := by linarith [h.2]
  rw [lt_div_iff₀ hk] at h2
  have e : (O.F x - 1 / 2 ^ k) * (2:ℝ) ^ k = 2 ^ k * O.F x - 1 := by field_simp
  linarith

lemma phi_hi {O : CDFOracle} (hO : O.Valid) (x k : ℕ) : (O.φ x k : ℝ) < 2 ^ k * O.F x + 1 := by
  have h := hO.approx_err x k
  unfold CDFOracle.approx at h
  have hk : (0:ℝ) < 2 ^ k := by positivity
  rw [abs_lt] at h
  have h2 : (O.φ x k : ℝ) / 2 ^ k < O.F x + 1 / 2 ^ k := by linarith [h.1]
  rw [div_lt_iff₀ hk] at h2
  have e : (O.F x + 1 / 2 ^ k) * (2:ℝ) ^ k = 2 ^ k * O.F x + 1 := by field_simp
  linarith

lemma est_fail {O : CDFOracle} (hO : O.Valid) (X0 j : ℕ) (aHi aLo : ℤ)
    (hH : aHi = O.φ X0 (j + 1)) (hL : aLo = if X0 = 0 then 0 else O.φ (X0 - 1) (j + 1))
    (hu : aHi - aLo - 2 < 4) : (2:ℝ) ^ (j + 1) * pmf O.F X0 < 8 := by
  have h1 := phi_lo hO X0 (j + 1)
  rw [← hH] at h1
  have hu' : (aHi : ℝ) - aLo - 2 < 4 := by exact_mod_cast hu
  unfold pmf cdfPrev
  by_cases hX : X0 = 0
  · rw [if_pos hX] at hL ⊢
    rw [hL] at hu'; push_cast at hu'; rw [sub_zero]; linarith
  · rw [if_neg hX] at hL ⊢
    have h2 := phi_hi hO (X0 - 1) (j + 1)
    rw [← hL] at h2
    rw [mul_sub]; linarith

lemma ite_cases (b : Bool) (e : ℤ) (P : ℤ → Prop) (h1 : P e) (h2 : P (e + 1)) :
    P (if b = true then e else e + 1) := by cases b <;> simpa

lemma clr (w : ℕ) (A B : ℤ) :
    ((bitLen A : ℤ) - bitLen B ≤ (ceilLog2Ratio w A B).val) ∧
    (ceilLog2Ratio w A B).val ≤ (bitLen A : ℤ) - bitLen B + 1 ∧
    (ceilLog2Ratio w A B).led.maxBits ≤ max (bitLen A) (bitLen B) + 1 := by
  unfold ceilLog2Ratio
  simp only [bind_val, bind_bits, pure_val, pure_bits]
  simp only [bitLengthZ, bigOp_val, bigOp_bits, List.foldr]
  by_cases h : (0:ℤ) ≤ (bitLen A : ℤ) - bitLen B
  · simp only [h, if_true, ↓reduceIte, bind_val, bind_bits, shlZ, leZ, bigOp_val, bigOp_bits,
      List.foldr]
    have := bl_shl B ((bitLen A : ℤ) - bitLen B).toNat
    exact ⟨ite_cases _ _ (fun v => (bitLen A : ℤ) - bitLen B ≤ v) (by omega) (by omega),
      ite_cases _ _ (fun v => v ≤ (bitLen A : ℤ) - bitLen B + 1) (by omega) (by omega),
      by erw [pure_bits]; omega⟩
  · simp only [h, if_false, ↓reduceIte, bind_val, bind_bits, shlZ, leZ, bigOp_val, bigOp_bits,
      List.foldr]
    have := bl_shl A (-((bitLen A : ℤ) - bitLen B)).toNat
    exact ⟨ite_cases _ _ (fun v => (bitLen A : ℤ) - bitLen B ≤ v) (by omega) (by omega),
      ite_cases _ _ (fun v => v ≤ (bitLen A : ℤ) - bitLen B + 1) (by omega) (by omega),
      by erw [pure_bits]; omega⟩

structure EInv (O : CDFOracle) (X0 : ℕ) (e : EstState) : Prop where
  hex : e.x = X0
  hnu : e.ν = 1
  haH : bitLen e.aHi ≤ e.j + 2
  haL : bitLen e.aLo ≤ e.j + 2
  hu : bitLen e.u ≤ e.j + 4
  hqlo : e.pc = .qLo → e.aHi = O.φ X0 (e.j + 1)
  htest : e.pc = .test → e.aHi = O.φ X0 (e.j + 1) ∧
    e.aLo = (if X0 = 0 then 0 else O.φ (X0 - 1) (e.j + 1))
  hj : e.j = 0 ∨ (2:ℝ) ^ e.j * pmf O.F X0 < 8

lemma EInv_init (O : CDFOracle) (X0 : ℕ) : EInv O X0 (EstState.init X0 1) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> simp [EstState.init, bitLen]

lemma est_step (w : ℕ) (O : CDFOracle) (hO : O.Valid) (X0 : ℕ) (e : EstState) (he : EInv O X0 e)
    (r : Charged EstState) (hr : StepOf (estimatePMF w) O.toOracleAccess e r) :
    EInv O X0 r.val ∧ e.j ≤ r.val.j ∧ r.led.maxBits ≤ e.j + 4 := by
  obtain ⟨x, ν, j, aH, aL, u, pc⟩ := e
  obtain ⟨hex, hnu, haH, haL, hu, hqlo, htest, hj⟩ := he
  simp only at hex hnu haH haL hu hqlo htest hj
  subst hex hnu
  cases pc with
  | done => simp [StepOf, estimatePMF, estStep] at hr
  | qHi =>
    simp only [StepOf, estimatePMF, estStep] at hr
    subst hr
    simp only [pure_val, pure_bits]
    exact ⟨⟨rfl, rfl, bl_phi hO _ _, haL, hu, fun _ => rfl, by simp, hj⟩, le_rfl, by omega⟩
  | qLo =>
    have hH := hqlo rfl
    by_cases hx : x = 0
    · simp only [StepOf, estimatePMF, estStep, hx, if_true] at hr
      subst hr
      simp only [pure_val, pure_bits]
      exact ⟨⟨by simp [hx], rfl, haH, by simp [bitLen], hu, by simp, fun _ => ⟨hH, by simp [hx]⟩, hj⟩,
        le_rfl, by omega⟩
    · simp only [StepOf, estimatePMF, estStep, hx, if_false] at hr
      subst hr
      simp only [pure_val, pure_bits]
      exact ⟨⟨rfl, rfl, haH, bl_phi hO _ _, hu, by simp, fun _ => ⟨hH, by simp [hx]⟩, hj⟩,
        le_rfl, by omega⟩
  | test =>
    obtain ⟨hH, hL⟩ := htest rfl
    simp only [StepOf, estimatePMF, estStep] at hr
    subst hr
    simp only [subZ, mulZ, leZ, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
      List.foldr, Nat.cast_one, mul_one]
    have b1 := bl_sub' aH aL
    have b2 := bl_sub' (aH - aL) 2
    rw [bl_two] at b2
    by_cases hok : (4:ℤ) ≤ aH - aL - 2
    · simp only [hok, decide_true, ↓reduceIte]
      refine ⟨⟨rfl, rfl, haH, haL, by simp only [bl_two] at *; omega, by simp, by simp, hj⟩, le_rfl, ?_⟩
      simp only [bl_four, bl_one, bl_two, max_le_iff]; omega
    · simp only [hok, decide_false, ↓reduceIte, Bool.false_eq_true]
      have hf : (2:ℝ) ^ (j + 1) * pmf O.F x < 8 := est_fail hO x j aH aL hH hL (by omega)
      refine ⟨⟨rfl, rfl, by simp only; omega, by simp only; omega, by simp only; omega, by simp,
        by simp, Or.inr hf⟩, by simp, ?_⟩
      simp only [bl_four, bl_one, bl_two, max_le_iff]; omega

def BF (M0 r0 : ℕ) (s : RecState) : ℕ := Nat.size M0 + s.sv + s.κ + r0 + 6

structure RInv (O : CDFOracle) (Z0 M0 Δ0 X0 r0 : ℕ) (s : RecState) : Prop where
  hZ : s.Z = Z0
  hM : s.M = M0
  hΔ : s.Δ = Δ0
  hX : s.X = X0
  hr : s.r = r0
  he : EInv O X0 s.est
  hbs : s.bs < 2 ^ (max r0 s.sv)
  hbs0 : s.pc = .est ∨ s.pc = .setS ∨ s.pc = .read → s.bs < 2 ^ r0
  hpre : s.pc = .est ∨ s.pc = .setS → s.sv = 0 ∧ s.κ = 0
  hsv : s.sv ≤ Nat.size Δ0 + s.est.j + 2
  hκ : s.κ ≤ s.sv + Nat.size M0
  haLo : bitLen s.aLo ≤ s.κ + 2
  haHi : bitLen s.aHi ≤ s.κ + 2
  hUm : bitLen s.Um ≤ BF M0 r0 s
  hUp : bitLen s.Up ≤ BF M0 r0 s
  hV : bitLen s.V ≤ BF M0 r0 s
  hZ' : Nat.size s.Z' ≤ BF M0 r0 s
  hM' : Nat.size s.M' ≤ BF M0 r0 s

def RU (M0 Δ0 X0 r0 : ℕ) (s : RecState) : ℕ :=
  Nat.size M0 + Nat.size Δ0 + Nat.size X0 + r0 + s.est.j + 4

lemma rec_size_le (O : CDFOracle) (Z0 M0 Δ0 X0 r0 : ℕ) (hZM : Z0 < M0) (s : RecState)
    (h : RInv O Z0 M0 Δ0 X0 r0 s) : recSize s ≤ 25 * RU M0 Δ0 X0 r0 s := by
  obtain ⟨hZ, hM, hΔ, hX, hr, he, hbs, -, -, hsv, hκ, haLo, haHi, hUm, hUp, hV, hZ', hM'⟩ := h
  obtain ⟨hex, hnu, haH, haL, hu, -, -, -⟩ := he
  have f1 : bitLen (s.Z:ℤ) ≤ Nat.size M0 := by rw [bl_nat, hZ]; exact size_mono hZM.le
  have f2 : bitLen (s.M:ℤ) = Nat.size M0 := by rw [bl_nat, hM]
  have f3 : bitLen (s.Δ:ℤ) = Nat.size Δ0 := by rw [bl_nat, hΔ]
  have f4 : bitLen (s.X:ℤ) = Nat.size X0 := by rw [bl_nat, hX]
  have f5 : bitLen (s.r:ℤ) ≤ r0 := by rw [bl_nat, hr]; exact size_le_self _
  have f6 : bitLen (s.bs:ℤ) ≤ max r0 s.sv := by rw [bl_nat]; exact size_lt_pow hbs
  have f7 : bitLen (s.est.x:ℤ) = Nat.size X0 := by rw [bl_nat, hex]
  have f8 : bitLen (s.est.ν:ℤ) = 1 := by rw [hnu]; decide
  have f9 : bitLen (s.est.j:ℤ) ≤ s.est.j := by rw [bl_nat]; exact size_le_self _
  have f10 : bitLen (s.sv:ℤ) ≤ s.sv := by rw [bl_nat]; exact size_le_self _
  have f11 : bitLen (s.κ:ℤ) ≤ s.κ := by rw [bl_nat]; exact size_le_self _
  have f12 : bitLen (s.Z':ℤ) = Nat.size s.Z' := bl_nat _
  have f13 : bitLen (s.M':ℤ) = Nat.size s.M' := bl_nat _
  unfold recSize estSize RU
  unfold BF at hUm hUp hV hZ' hM'
  omega

lemma RInv_init (O : CDFOracle) (Z0 M0 Δ0 X0 r0 bs0 : ℕ) (hbs : bs0 < 2 ^ r0) :
    RInv O Z0 M0 Δ0 X0 r0 (RecState.init Z0 M0 Δ0 X0 r0 bs0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, EInv_init O X0, ?_, fun _ => hbs, fun _ => ⟨rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [RecState.init, BF, bitLen, EstState.init] <;> omega

lemma rec_est_cases (w : ℕ) (O : OracleAccess) (s : RecState) (hpc : s.pc = .est)
    (r : Charged RecState) (hr : StepOf (recycle w) O s r) :
    (r = pure { s with pc := .setS }) ∨
    (∃ r', StepOf (estimatePMF w) O s.est r' ∧
      r = r'.mapVal (fun e => { s with est := e, pc := .est })) := by
  simp only [StepOf, recycle, recStep, hpc] at hr
  cases h : estStep w s.est with
  | halt => simp only [h] at hr; exact Or.inl hr
  | compute nx =>
    simp only [h, Action.lift] at hr
    exact Or.inr ⟨nx, by simp only [StepOf, estimatePMF, h], hr⟩
  | coin nx =>
    simp only [h, Action.lift] at hr
    obtain ⟨b, hb⟩ := hr
    exact Or.inr ⟨nx b, by simp only [StepOf, estimatePMF, h]; exact ⟨b, rfl⟩, hb⟩
  | coins m nx =>
    simp only [h, Action.lift] at hr
    obtain ⟨v, hv, hb⟩ := hr
    exact Or.inr ⟨nx v, by simp only [StepOf, estimatePMF, h]; exact ⟨v, hv, rfl⟩, hb⟩
  | query x k nx =>
    simp only [h, Action.lift] at hr
    exact Or.inr ⟨nx (O.φ x k), by simp only [StepOf, estimatePMF, h], hr⟩

lemma pow_le_max_left (a b : ℕ) : 2 ^ a ≤ 2 ^ (max a b) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
lemma pow_le_max_right (a b : ℕ) : 2 ^ b ≤ 2 ^ (max a b) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)

set_option maxHeartbeats 4000000 in
lemma rec_final_le (w : ℕ) (O : CDFOracle) (hO : O.Valid) (Z0 M0 Δ0 X0 r0 : ℕ) (hZM : Z0 < M0)
    (s : RecState) (hs : RInv O Z0 M0 Δ0 X0 r0 s) (hpc : s.pc = .final) (hrs : s.r ≤ s.sv)
    (r : Charged RecState) (hr : StepOf (recycle w) O.toOracleAccess s r) :
    RInv O Z0 M0 Δ0 X0 r0 r.val ∧ RU M0 Δ0 X0 r0 s ≤ RU M0 Δ0 X0 r0 r.val ∧
      r.led.maxBits ≤ 25 * RU M0 Δ0 X0 r0 r.val := by
  obtain ⟨hZ, hM, hΔ, hX, hr0, he, hbs, hbs0, hpre, hsv, hκ, haLo, haHi, hUm, hUp, hV, hZ', hM'⟩ := hs
  have hLZ : Nat.size Z0 ≤ Nat.size M0 := size_mono hZM.le
  simp only [StepOf, recycle, recStep, hpc] at hr
  subst hr
  have hden : (1:ℤ) ≤ 2 ^ (s.κ + 1) := by
    have : (0:ℤ) < 2 ^ (s.κ + 1) := by positivity
    omega
  have fM : bitLen (s.M:ℤ) = Nat.size M0 := by rw [bl_nat, hM]
  have fZ : bitLen (s.Z:ℤ) ≤ Nat.size M0 := by rw [bl_nat, hZ]; exact hLZ
  have k1 := bl_pow2 (s.κ + 1)
  have bsm : bitLen ((s.M:ℤ) * 2 ^ s.sv) ≤ Nat.size M0 + s.sv + 1 := by
    have := bl_shl (s.M:ℤ) s.sv; omega
  have blo1 : bitLen (s.aLo + 1) ≤ s.κ + 3 :=
    bl_add (k := s.κ + 2) haLo (by rw [bl_one]; omega)
  have bnlo : bitLen ((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1)) ≤ Nat.size M0 + s.sv + s.κ + 4 := by
    have := bl_mul ((s.M:ℤ) * 2 ^ s.sv) (s.aLo + 1); omega
  have bum : bitLen (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))) ≤ Nat.size M0 + s.sv + s.κ + 4 :=
    (bl_cdiv _ _ hden).trans bnlo
  have bhi1 : bitLen (s.aHi - 1) ≤ s.κ + 3 :=
    bl_sub (k := s.κ + 2) haHi (by rw [bl_one]; omega)
  have bnhi : bitLen ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) ≤ Nat.size M0 + s.sv + s.κ + 4 := by
    have := bl_mul ((s.M:ℤ) * 2 ^ s.sv) (s.aHi - 1); omega
  have bup : bitLen (Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1))) ≤ Nat.size M0 + s.sv + s.κ + 4 :=
    (bl_fdiv _ _ hden).trans bnhi
  have bzs : bitLen ((s.Z:ℤ) * 2 ^ s.sv) ≤ Nat.size M0 + s.sv + 1 := by
    have := bl_shl (s.Z:ℤ) s.sv; omega
  have kb : bitLen (s.bs:ℤ) ≤ r0 + s.sv := by
    rw [bl_nat]; apply size_lt_pow
    exact lt_of_lt_of_le hbs (Nat.pow_le_pow_right (by norm_num) (by omega))
  have blow : bitLen (s.bs:ℤ) ≤ r0 + s.sv := kb
  have bv : bitLen ((s.Z:ℤ) * 2 ^ s.sv + (s.bs:ℤ)) ≤ Nat.size M0 + s.sv + r0 + 2 :=
    bl_add (k := Nat.size M0 + s.sv + r0 + 1) (by omega) (by omega)
  have bz : bitLen (((s.Z:ℤ) * 2 ^ s.sv + (s.bs:ℤ)) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1))))) ≤ Nat.size M0 + s.sv + s.κ + r0 + 5 :=
    bl_sub (k := Nat.size M0 + s.sv + s.κ + r0 + 4) (by omega) (by omega)
  have bm : bitLen ((Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1))) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1))))) ≤ Nat.size M0 + s.sv + s.κ + 5 :=
    bl_sub (k := Nat.size M0 + s.sv + s.κ + 4) (by omega) (by omega)
  have sz := size_toNat_le (((s.Z:ℤ) * 2 ^ s.sv + (s.bs:ℤ)) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))))
  have sm := size_toNat_le ((Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1))) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))))
  clear hbs0 hpre
  simp only [pow2, shlZ, addZ, mulZ, cdivZ, subZ, fdivZ, leZ, ltZ, bind_val, bind_bits,
    bigOp_val, bigOp_bits, pure_val, pure_bits, List.foldr]
  simp only [hrs, ↓reduceIte, pure_val, pure_bits, bind_val, bind_bits, bigOp_val, bigOp_bits,
    List.foldr]
  by_cases hc1 : (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))) ≤ ((s.Z:ℤ) * 2 ^ s.sv + (s.bs:ℤ))
  · by_cases hc2 : ((s.Z:ℤ) * 2 ^ s.sv + (s.bs:ℤ)) < (Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1)))
    · simp only [hc1, hc2, decide_true, Bool.and_self, ↓reduceIte, bind_val, bind_bits,
        bigOp_val, bigOp_bits, pure_val, pure_bits, List.foldr]
      refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h,
        fun h => by simp at h, hsv, hκ, haLo, haHi, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩ <;>
        simp only [BF, RU, max_le_iff, Nat.size_zero, Nat.size_one, bl_one] at * <;> omega
    · simp only [hc1, hc2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, pure_val, pure_bits]
      refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h,
        fun h => by simp at h, hsv, hκ, haLo, haHi, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩ <;>
        simp only [BF, RU, max_le_iff, Nat.size_zero, Nat.size_one, bl_one] at * <;> omega
  · simp only [hc1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_val,
      pure_bits]
    refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h,
      fun h => by simp at h, hsv, hκ, haLo, haHi, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩ <;>
      simp only [BF, RU, max_le_iff, Nat.size_zero, Nat.size_one, bl_one] at * <;> omega

set_option maxHeartbeats 4000000 in
lemma rec_final_gt (w : ℕ) (O : CDFOracle) (hO : O.Valid) (Z0 M0 Δ0 X0 r0 : ℕ) (hZM : Z0 < M0)
    (s : RecState) (hs : RInv O Z0 M0 Δ0 X0 r0 s) (hpc : s.pc = .final) (hrs : ¬ s.r ≤ s.sv)
    (r : Charged RecState) (hr : StepOf (recycle w) O.toOracleAccess s r) :
    RInv O Z0 M0 Δ0 X0 r0 r.val ∧ RU M0 Δ0 X0 r0 s ≤ RU M0 Δ0 X0 r0 r.val ∧
      r.led.maxBits ≤ 25 * RU M0 Δ0 X0 r0 r.val := by
  obtain ⟨hZ, hM, hΔ, hX, hr0, he, hbs, hbs0, hpre, hsv, hκ, haLo, haHi, hUm, hUp, hV, hZ', hM'⟩ := hs
  have hLZ : Nat.size Z0 ≤ Nat.size M0 := size_mono hZM.le
  simp only [StepOf, recycle, recStep, hpc] at hr
  subst hr
  have hden : (1:ℤ) ≤ 2 ^ (s.κ + 1) := by
    have : (0:ℤ) < 2 ^ (s.κ + 1) := by positivity
    omega
  have fM : bitLen (s.M:ℤ) = Nat.size M0 := by rw [bl_nat, hM]
  have fZ : bitLen (s.Z:ℤ) ≤ Nat.size M0 := by rw [bl_nat, hZ]; exact hLZ
  have k1 := bl_pow2 (s.κ + 1)
  have bsm : bitLen ((s.M:ℤ) * 2 ^ s.sv) ≤ Nat.size M0 + s.sv + 1 := by
    have := bl_shl (s.M:ℤ) s.sv; omega
  have blo1 : bitLen (s.aLo + 1) ≤ s.κ + 3 :=
    bl_add (k := s.κ + 2) haLo (by rw [bl_one]; omega)
  have bnlo : bitLen ((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1)) ≤ Nat.size M0 + s.sv + s.κ + 4 := by
    have := bl_mul ((s.M:ℤ) * 2 ^ s.sv) (s.aLo + 1); omega
  have bum : bitLen (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))) ≤ Nat.size M0 + s.sv + s.κ + 4 :=
    (bl_cdiv _ _ hden).trans bnlo
  have bhi1 : bitLen (s.aHi - 1) ≤ s.κ + 3 :=
    bl_sub (k := s.κ + 2) haHi (by rw [bl_one]; omega)
  have bnhi : bitLen ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) ≤ Nat.size M0 + s.sv + s.κ + 4 := by
    have := bl_mul ((s.M:ℤ) * 2 ^ s.sv) (s.aHi - 1); omega
  have bup : bitLen (Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1))) ≤ Nat.size M0 + s.sv + s.κ + 4 :=
    (bl_fdiv _ _ hden).trans bnhi
  have bzs : bitLen ((s.Z:ℤ) * 2 ^ s.sv) ≤ Nat.size M0 + s.sv + 1 := by
    have := bl_shl (s.Z:ℤ) s.sv; omega
  have kb : bitLen (s.bs:ℤ) ≤ r0 + s.sv := by
    rw [bl_nat]; apply size_lt_pow
    exact lt_of_lt_of_le hbs (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp2 : (1:ℤ) ≤ 2 ^ (s.r - s.sv) := by
    have : (0:ℤ) < 2 ^ (s.r - s.sv) := by positivity
    omega
  have blow : bitLen (Int.fdiv (s.bs:ℤ) (2 ^ (s.r - s.sv))) ≤ r0 + s.sv :=
    (bl_fdiv _ _ hp2).trans kb
  have bv : bitLen ((s.Z:ℤ) * 2 ^ s.sv + Int.fdiv (s.bs:ℤ) (2 ^ (s.r - s.sv))) ≤ Nat.size M0 + s.sv + r0 + 2 :=
    bl_add (k := Nat.size M0 + s.sv + r0 + 1) (by omega) (by omega)
  have bz : bitLen (((s.Z:ℤ) * 2 ^ s.sv + Int.fdiv (s.bs:ℤ) (2 ^ (s.r - s.sv))) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1))))) ≤ Nat.size M0 + s.sv + s.κ + r0 + 5 :=
    bl_sub (k := Nat.size M0 + s.sv + s.κ + r0 + 4) (by omega) (by omega)
  have bm : bitLen ((Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1))) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1))))) ≤ Nat.size M0 + s.sv + s.κ + 5 :=
    bl_sub (k := Nat.size M0 + s.sv + s.κ + 4) (by omega) (by omega)
  have sz := size_toNat_le (((s.Z:ℤ) * 2 ^ s.sv + Int.fdiv (s.bs:ℤ) (2 ^ (s.r - s.sv))) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))))
  have sm := size_toNat_le ((Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1))) - (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))))
  clear hbs0 hpre
  simp only [pow2, shlZ, addZ, mulZ, cdivZ, subZ, fdivZ, leZ, ltZ, bind_val, bind_bits,
    bigOp_val, bigOp_bits, pure_val, pure_bits, List.foldr]
  simp only [hrs, ↓reduceIte, pure_val, pure_bits, bind_val, bind_bits, bigOp_val, bigOp_bits,
    List.foldr, shrZ]
  by_cases hc1 : (-(Int.fdiv (-((s.M:ℤ) * 2 ^ s.sv * (s.aLo + 1))) (2 ^ (s.κ + 1)))) ≤ ((s.Z:ℤ) * 2 ^ s.sv + Int.fdiv (s.bs:ℤ) (2 ^ (s.r - s.sv)))
  · by_cases hc2 : ((s.Z:ℤ) * 2 ^ s.sv + Int.fdiv (s.bs:ℤ) (2 ^ (s.r - s.sv))) < (Int.fdiv ((s.M:ℤ) * 2 ^ s.sv * (s.aHi - 1)) (2 ^ (s.κ + 1)))
    · simp only [hc1, hc2, decide_true, Bool.and_self, ↓reduceIte, bind_val, bind_bits,
        bigOp_val, bigOp_bits, pure_val, pure_bits, List.foldr]
      refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h,
        fun h => by simp at h, hsv, hκ, haLo, haHi, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩ <;>
        simp only [BF, RU, max_le_iff, Nat.size_zero, Nat.size_one, bl_one] at * <;> omega
    · simp only [hc1, hc2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, pure_val, pure_bits]
      refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h,
        fun h => by simp at h, hsv, hκ, haLo, haHi, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩ <;>
        simp only [BF, RU, max_le_iff, Nat.size_zero, Nat.size_one, bl_one] at * <;> omega
  · simp only [hc1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_val,
      pure_bits]
    refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h,
      fun h => by simp at h, hsv, hκ, haLo, haHi, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩ <;>
      simp only [BF, RU, max_le_iff, Nat.size_zero, Nat.size_one, bl_one] at * <;> omega


set_option maxHeartbeats 2000000 in
lemma rec_step (w : ℕ) (O : CDFOracle) (hO : O.Valid) (Z0 M0 Δ0 X0 r0 : ℕ) (hZM : Z0 < M0)
    (s : RecState) (hs : RInv O Z0 M0 Δ0 X0 r0 s) (r : Charged RecState)
    (hr : StepOf (recycle w) O.toOracleAccess s r) :
    RInv O Z0 M0 Δ0 X0 r0 r.val ∧ RU M0 Δ0 X0 r0 s ≤ RU M0 Δ0 X0 r0 r.val ∧
      r.led.maxBits ≤ 25 * RU M0 Δ0 X0 r0 r.val := by
  obtain ⟨hZ, hM, hΔ, hX, hr0, he, hbs, hbs0, hpre, hsv, hκ, haLo, haHi, hUm, hUp, hV, hZ', hM'⟩ := hs
  have hLZ : Nat.size Z0 ≤ Nat.size M0 := size_mono hZM.le
  cases hpc : s.pc with
  | est =>
    obtain ⟨hsv0, hκ0⟩ := hpre (Or.inl hpc)
    rcases rec_est_cases w O.toOracleAccess s hpc r hr with rfl | ⟨r', hr', rfl⟩
    · simp only [pure_val, pure_bits]
      exact ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun _ => hbs0 (Or.inl hpc), fun _ => ⟨hsv0, hκ0⟩, hsv,
        hκ, haLo, haHi, hUm, hUp, hV, hZ', hM'⟩, le_rfl, Nat.zero_le _⟩
    · obtain ⟨he', hj', hb'⟩ := est_step w O hO X0 s.est he r' hr'
      simp only [mapVal_val, mapVal_bits]
      refine ⟨⟨hZ, hM, hΔ, hX, hr0, he', hbs, fun _ => hbs0 (Or.inl hpc), fun _ => ⟨hsv0, hκ0⟩,
        ?_, hκ, haLo, haHi, hUm, hUp, hV, hZ', hM'⟩, ?_, ?_⟩
      · simp only; omega
      · simp only [RU]; omega
      · simp only [RU]; omega
  | setS =>
    obtain ⟨hsv0, hκ0⟩ := hpre (Or.inr hpc)
    have hb0 := hbs0 (Or.inr (Or.inl hpc))
    simp only [StepOf, recycle, recStep, hpc] at hr
    subst hr
    simp only [shlZ, mulZ, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
      List.foldr]
    obtain ⟨c1, c2, c3⟩ := clr w ((s.Δ:ℤ) * 2 ^ (s.est.j + 1)) ((s.M:ℤ) * s.est.u)
    obtain ⟨d1, d2, d3⟩ := clr w (s.M:ℤ) 1
    have eA := bl_shl (s.Δ:ℤ) (s.est.j + 1)
    have eB := bl_mul (s.M:ℤ) s.est.u
    have fΔ : bitLen (s.Δ:ℤ) = Nat.size Δ0 := by rw [bl_nat, hΔ]
    have fM : bitLen (s.M:ℤ) = Nat.size M0 := by rw [bl_nat, hM]
    rw [bl_one] at d1 d2 d3
    have hu := he.hu
    refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, lt_of_lt_of_le hb0 (pow_le_max_left _ _), fun _ => hb0,
      fun h => by simp at h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only [BF]; simp only [BF] at hUm; omega
    · simp only [BF]; simp only [BF] at hUp; omega
    · simp only [BF]; simp only [BF] at hV; omega
    · simp only [BF]; simp only [BF] at hZ'; omega
    · simp only [BF]; simp only [BF] at hM'; omega
    · simp only [RU, max_le_iff]; omega
  | read =>
    have hb0 := hbs0 (Or.inr (Or.inr hpc))
    have hb1 : s.bs < 2 ^ s.r := by rw [hr0]; exact hb0
    by_cases hlt : s.r < s.sv
    · simp only [StepOf, recycle, recStep, hpc, hlt, if_true] at hr
      obtain ⟨v, hv, rfl⟩ := hr
      simp only [shlZ, addZ, bind_val, bind_bits, bigOp_val, bigOp_bits, pure_val, pure_bits,
        List.foldr]
      have hP : 2 ^ s.sv = 2 ^ s.r * 2 ^ (s.sv - s.r) := by rw [← pow_add]; congr 1; omega
      have hval : s.bs * 2 ^ (s.sv - s.r) + v < 2 ^ s.sv := by
        rw [hP]
        calc s.bs * 2 ^ (s.sv - s.r) + v < s.bs * 2 ^ (s.sv - s.r) + 2 ^ (s.sv - s.r) := by omega
          _ = (s.bs + 1) * 2 ^ (s.sv - s.r) := by ring
          _ ≤ 2 ^ s.r * 2 ^ (s.sv - s.r) := Nat.mul_le_mul_right _ hb1
      have ecast : ((s.bs:ℤ) * 2 ^ (s.sv - s.r) + (v:ℤ)) = ((s.bs * 2 ^ (s.sv - s.r) + v : ℕ) : ℤ) := by
        push_cast; ring
      have e1 : ((s.bs:ℤ) * 2 ^ (s.sv - s.r) + (v:ℤ)).toNat = s.bs * 2 ^ (s.sv - s.r) + v := by
        rw [ecast, Int.toNat_natCast]
      have k1 : bitLen ((s.bs:ℤ) * 2 ^ (s.sv - s.r)) ≤ s.sv + 1 := by
        have := bl_shl (s.bs:ℤ) (s.sv - s.r); rw [bl_nat] at this; have := size_lt_pow hb1; omega
      have k2 : bitLen (v:ℤ) ≤ s.sv := by rw [bl_nat]; have := size_lt_pow hv; omega
      have k3 : bitLen ((s.bs:ℤ) * 2 ^ (s.sv - s.r) + (v:ℤ)) ≤ s.sv := by
        rw [bl_cast_eq _ _ ecast]; exact size_lt_pow hval
      have k0 : bitLen (s.bs:ℤ) ≤ s.r := by rw [bl_nat]; exact size_lt_pow hb1
      refine ⟨⟨hZ, hM, hΔ, hX, hr0, he, ?_, fun h => by simp at h, fun h => by simp at h, hsv, hκ,
        haLo, haHi, hUm, hUp, hV, hZ', hM'⟩, le_rfl, ?_⟩
      · simp only [e1]; exact lt_of_lt_of_le hval (pow_le_max_right _ _)
      · simp only [RU, max_le_iff]; omega
    · simp only [StepOf, recycle, recStep, hpc, hlt, if_false] at hr
      subst hr
      simp only [pure_val, pure_bits]
      exact ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h, fun h => by simp at h, hsv, hκ,
        haLo, haHi, hUm, hUp, hV, hZ', hM'⟩, le_rfl, Nat.zero_le _⟩
  | qLo =>
    by_cases hx0 : s.X = 0
    · simp only [StepOf, recycle, recStep, hpc, hx0, if_true] at hr
      subst hr
      simp only [pure_val, pure_bits]
      exact ⟨⟨hZ, hM, hΔ, by simp only; rw [← hX, hx0], hr0, he, hbs, fun h => by simp at h,
        fun h => by simp at h, hsv, hκ, by simp [bitLen], haHi, hUm, hUp, hV, hZ', hM'⟩, le_rfl, Nat.zero_le _⟩
    · simp only [StepOf, recycle, recStep, hpc, hx0, if_false] at hr
      subst hr
      simp only [pure_val, pure_bits]
      exact ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h, fun h => by simp at h, hsv, hκ,
        bl_phi hO _ _, haHi, hUm, hUp, hV, hZ', hM'⟩, le_rfl, Nat.zero_le _⟩
  | qHi =>
    simp only [StepOf, recycle, recStep, hpc] at hr
    subst hr
    simp only [pure_val, pure_bits]
    exact ⟨⟨hZ, hM, hΔ, hX, hr0, he, hbs, fun h => by simp at h, fun h => by simp at h, hsv, hκ,
      haLo, bl_phi hO _ _, hUm, hUp, hV, hZ', hM'⟩, le_rfl, Nat.zero_le _⟩
  | done => simp [StepOf, recycle, recStep, hpc] at hr
  | final =>
    by_cases hrs : s.r ≤ s.sv
    · exact rec_final_le w O hO Z0 M0 Δ0 X0 r0 hZM s ⟨hZ, hM, hΔ, hX, hr0, he, hbs, hbs0, hpre, hsv, hκ,
        haLo, haHi, hUm, hUp, hV, hZ', hM'⟩ hpc hrs r hr
    · exact rec_final_gt w O hO Z0 M0 Δ0 X0 r0 hZM s ⟨hZ, hM, hΔ, hX, hr0, he, hbs, hbs0, hpre, hsv, hκ,
        haLo, haHi, hUm, hUp, hV, hZ', hM'⟩ hpc hrs r hr

theorem rec_run_space (w : ℕ) (O : CDFOracle) (hO : O.Valid) (Z0 M0 Δ0 X0 r0 bs0 : ℕ)
    (hZM : Z0 < M0) (hbs : bs0 < 2 ^ r0) (ω : ℕ → Bool) (c : Config RecState)
    (hc : (recycle w).run O.toOracleAccess w ω (RecState.init Z0 M0 Δ0 X0 r0 bs0) = some c) :
    RInv O Z0 M0 Δ0 X0 r0 c.st ∧ c.space ≤ 50 * RU M0 Δ0 X0 r0 c.st := by
  refine run_space (recycle w) O.toOracleAccess w ω (RInv O Z0 M0 Δ0 X0 r0)
    (fun s => 50 * RU M0 Δ0 X0 r0 s) ?_ _ (RInv_init O Z0 M0 Δ0 X0 r0 bs0 hbs) ?_ c hc
  · intro s hs r hr
    obtain ⟨h1, h2, h3⟩ := rec_step w O hO Z0 M0 Δ0 X0 r0 hZM s hs r hr
    have g1 := rec_size_le O Z0 M0 Δ0 X0 r0 hZM s hs
    have g2 := rec_size_le O Z0 M0 Δ0 X0 r0 hZM _ h1
    refine ⟨h1, by omega, ?_⟩
    show max (recSize s) (recSize r.val) + r.led.maxBits ≤ 50 * RU M0 Δ0 X0 r0 r.val
    omega
  · have := rec_size_le O Z0 M0 Δ0 X0 r0 hZM _ (RInv_init O Z0 M0 Δ0 X0 r0 bs0 hbs)
    show recSize _ ≤ _
    omega


theorem is_run_space (w : ℕ) (hw : 1 ≤ w) (O : CDFOracle) (hO : O.Valid) (Z0 M0 : ℕ)
    (hZM : Z0 < M0) (ω : ℕ → Bool) (c : Config ISState)
    (hc : (intervalSample w).run O.toOracleAccess w ω (ISState.init Z0 M0) = some c) :
    ISInv Z0 M0 c.st ∧ c.space ≤ 12 * ISU M0 c.st := by
  refine run_space (intervalSample w) O.toOracleAccess w ω (ISInv Z0 M0) (fun s => 12 * ISU M0 s)
    ?_ _ (ISInv_init Z0 M0) ?_ c hc
  · intro s hs r hr
    obtain ⟨h1, h2, h3⟩ := is_step w hw O hO Z0 M0 hZM s hs r hr
    have g1 := is_size_le Z0 M0 hZM s hs
    have g2 := is_size_le Z0 M0 hZM _ h1
    refine ⟨h1, by omega, ?_⟩
    show max (isSize s) (isSize r.val) + r.led.maxBits ≤ 12 * ISU M0 r.val
    omega
  · have := is_size_le Z0 M0 hZM _ (ISInv_init Z0 M0)
    show isSize _ ≤ _
    omega

theorem det : F17Prob.DetBound := by
  intro w hw O hO Z M Δ hZM ω out h
  unfold sampleRun at h
  split at h
  · cases h
  · rename_i c1 hc1
    split at h
    · cases h
    · rename_i c2 hc2
      cases h
      obtain ⟨hI, hs1⟩ := is_run_space w hw O hO Z M hZM ω c1 hc1
      obtain ⟨hR, hs2⟩ := rec_run_space w O hO Z M Δ c1.st.lo c1.st.r c1.st.bs hZM hI.hbs _ c2 hc2
      refine ⟨⟨c1, hc1, rfl, rfl⟩, c2.st.est.j, hR.he.hj, ?_⟩
      have hrt := hI.hrt
      unfold ISU at hs1
      unfold RU at hs2
      show max c1.space c2.space ≤
        50 * (c1.st.t + Nat.size M + Nat.size Δ + Nat.size c1.st.lo + c2.st.est.j + 4)
      omega

end F17Space

theorem solution :
    ∃ c K K' : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ O : CDFOracle, O.Valid → ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ →
      ∀ x : ℕ, 0 < pmf O.F x →
        (∀ l : ℝ, 1 ≤ l →
          stepMeasure M {p | p ∈ sampleEvent w O.toOracleAccess M Δ x ∧
              ENNReal.ofReal (c * (slog (x + Δ / pmf O.F x) + l)) ≤
                sampleRes w O.toOracleAccess M Δ Usage.space p} ≤
            ENNReal.ofReal (K * (2 : ℝ) ^ (-l)) *
              stepMeasure M (sampleEvent w O.toOracleAccess M Δ x)) ∧
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.space p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K' * slog (x + Δ / pmf O.F x)) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) :=
  F17Prob.main_of_det F17Space.det
