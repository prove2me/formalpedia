-- Prove2me | solution 1 for UnknownLoads.Refined.poisson_unit_jumps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:38:06.075163+00:00
-- url     : https://prove2.me/submissions/e296f47b-fbba-4bc0-af1c-c58545e9d0ad

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UnknownLoads.Refined.L6

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (N : BesbesZeevi.Parametric.PoissonProcess Ω P)

lemma count_law {x : ℝ} (hx : 0 ≤ x) :
    Measure.map (fun ω => N.count x ω) P = poissonMeasure x.toNNReal := by
  have h := N.incrementLaw 0 x le_rfl hx
  have e1 : (fun ω => N.count x ω - N.count 0 ω) = fun ω => N.count x ω := by
    funext ω; simp [N.zero]
  have e2 : (⟨x - 0, sub_nonneg.mpr hx⟩ : ℝ≥0) = x.toNNReal := by ext; simp [hx]
  rw [e1, e2] at h
  exact h

lemma lintegral_poisson (r : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    ∫⁻ k, g k ∂(poissonMeasure r) =
      ∑' k, ENNReal.ofReal (Real.exp (-r) * r ^ k / k.factorial) * g k := by
  rw [poissonMeasure, lintegral_sum_measure]
  congr 1; ext k
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma meas_count (x : ℝ) : Measurable (fun ω => (N.count x ω : ℝ)) :=
  measurable_from_nat.comp (N.measurable x)

lemma mgf_count {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * N.count x ω)) ∂P =
      ENNReal.ofReal (Real.exp (x * (Real.exp θ - 1))) := by
  have hm : Measurable (fun ω => N.count x ω) := N.measurable x
  have e := (lintegral_map (μ := P) (f := fun k : ℕ => ENNReal.ofReal (Real.exp (θ * k)))
    measurable_from_nat hm).symm
  rw [e, count_law N hx, lintegral_poisson]
  have hs : HasSum (fun k : ℕ => Real.exp (-x) * (x * Real.exp θ) ^ k / k.factorial)
      (Real.exp (x * (Real.exp θ - 1))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp (x * Real.exp θ)).mul_left (Real.exp (-x))
      using 1 <;>
    first
    | (ext k; ring)
    | (rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; ring_nf)
  have hterm : ∀ k : ℕ, ENNReal.ofReal (Real.exp (-((x.toNNReal : ℝ≥0) : ℝ)) *
        ((x.toNNReal : ℝ≥0) : ℝ) ^ k / k.factorial) * ENNReal.ofReal (Real.exp (θ * k)) =
      ENNReal.ofReal (Real.exp (-x) * (x * Real.exp θ) ^ k / k.factorial) := by
    intro k
    simp only [Real.coe_toNNReal _ hx]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq]

lemma tail_upper {x : ℝ} (hx : 0 ≤ x) {θ b : ℝ} (hθ : 0 ≤ θ) :
    P {ω | x + b ≤ (N.count x ω : ℝ)} ≤
      ENNReal.ofReal (Real.exp (x * (Real.exp θ - 1) - θ * (x + b))) := by
  have hsub : {ω | x + b ≤ (N.count x ω : ℝ)} ⊆
      {ω | ENNReal.ofReal (Real.exp (θ * (x + b))) ≤
        ENNReal.ofReal (Real.exp (θ * N.count x ω))} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hθ))
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div ?_ ?_ ENNReal.ofReal_ne_top).trans ?_
  · exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (meas_count N x)))).aemeasurable
  · simp [Real.exp_pos]
  · rw [mgf_count N hx, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]

lemma tail_lower {x : ℝ} (hx : 0 ≤ x) {θ b : ℝ} (hθ : 0 ≤ θ) :
    P {ω | (N.count x ω : ℝ) ≤ x - b} ≤
      ENNReal.ofReal (Real.exp (x * (Real.exp (-θ) - 1) + θ * (x - b))) := by
  have hsub : {ω | (N.count x ω : ℝ) ≤ x - b} ⊆
      {ω | ENNReal.ofReal (Real.exp (-θ * (x - b))) ≤
        ENNReal.ofReal (Real.exp (-θ * N.count x ω))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [mem_ofPred_eq] at hω
    nlinarith
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div ?_ ?_ ENNReal.ofReal_ne_top).trans ?_
  · exact (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_const.mul (meas_count N x)))).aemeasurable
  · simp [Real.exp_pos]
  · rw [mgf_count N hx, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    apply le_of_eq; congr 2; ring

lemma tail_two {x X b : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hb : 0 < b) (hbX : b ≤ X) :
    P {ω | b ≤ |(N.count x ω : ℝ) - x|} ≤
      ENNReal.ofReal (2 * Real.exp (-(b ^ 2 / (4 * X)))) := by
  have hX : 0 < X := lt_of_lt_of_le hb hbX
  set θ := b / (2 * X) with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one (by positivity)]; linarith
  have hθabs : |θ| ≤ 1 := by rw [abs_of_nonneg hθ0]; exact hθ1
  have hθabs' : |-θ| ≤ 1 := by rw [abs_neg]; exact hθabs
  have hq : X * θ ^ 2 - θ * b = -(b ^ 2 / (4 * X)) := by
    rw [hθdef]; field_simp; ring
  have hsub : {ω | b ≤ |(N.count x ω : ℝ) - x|} ⊆
      {ω | x + b ≤ (N.count x ω : ℝ)} ∪ {ω | (N.count x ω : ℝ) ≤ x - b} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at *
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have e1 := Real.abs_exp_sub_one_sub_id_le hθabs
  have e2 := Real.abs_exp_sub_one_sub_id_le hθabs'
  have h1 : P {ω | x + b ≤ (N.count x ω : ℝ)} ≤ ENNReal.ofReal (Real.exp (-(b ^ 2 / (4 * X)))) := by
    refine (tail_upper N hx hθ0).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [← hq]
    have := (abs_le.1 e1).2
    have hxθ : x * (Real.exp θ - 1 - θ) ≤ x * θ ^ 2 := mul_le_mul_of_nonneg_left this hx
    have : x * θ ^ 2 ≤ X * θ ^ 2 := mul_le_mul_of_nonneg_right hxX (sq_nonneg _)
    nlinarith
  have h2 : P {ω | (N.count x ω : ℝ) ≤ x - b} ≤ ENNReal.ofReal (Real.exp (-(b ^ 2 / (4 * X)))) := by
    refine (tail_lower N hx hθ0).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [← hq]
    have := (abs_le.1 e2).2
    rw [neg_sq] at this
    have hxθ : x * (Real.exp (-θ) - 1 - -θ) ≤ x * θ ^ 2 := mul_le_mul_of_nonneg_left this hx
    have : x * θ ^ 2 ≤ X * θ ^ 2 := mul_le_mul_of_nonneg_right hxX (sq_nonneg _)
    nlinarith
  rw [show (2 : ℝ) * Real.exp (-(b ^ 2 / (4 * X))) =
      Real.exp (-(b ^ 2 / (4 * X))) + Real.exp (-(b ^ 2 / (4 * X))) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

lemma summable_stretched {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(c * (n : ℝ) ^ β))) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ β) ^ (3 / β) * Real.exp (-c * (n : ℝ) ^ β))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / β) c hc).comp
      ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  filter_upwards [h1.eventually (ge_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have e : ((n : ℝ) ^ β) ^ (3 / β) = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_mul hn0.le, mul_div_cancel₀ _ hβ.ne']
    norm_num
  simp only [e] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : 0 < Real.exp (-(c * (n : ℝ) ^ β)) := Real.exp_pos _
  rw [show -c * (n : ℝ) ^ β = -(c * (n : ℝ) ^ β) by ring] at hn
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma det_bound {n : ℕ} {T b : ℝ} (hb : 0 < b) (ω : Ω)
    (hgrid : ∀ i ∈ Finset.range (⌈(n : ℝ) * T / b⌉₊ + 2),
      |(N.count (i * b) ω : ℝ) - i * b| < b)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ n * T) :
    |(N.count s ω : ℝ) - s| < 2 * b := by
  set i := ⌊s / b⌋₊ with hi
  have hi1 : (i : ℝ) ≤ s / b := Nat.floor_le (div_nonneg hs0 hb.le)
  have hi2 : s / b < i + 1 := Nat.lt_floor_add_one _
  have hiK : i ≤ ⌈(n : ℝ) * T / b⌉₊ := by
    have : s / b ≤ n * T / b := div_le_div_of_nonneg_right hsT hb.le
    exact_mod_cast hi1.trans (this.trans (Nat.le_ceil _))
  have hA : (i : ℝ) * b ≤ s := by rwa [le_div_iff₀ hb] at hi1
  have hB : s < ((i : ℝ) + 1) * b := by rwa [div_lt_iff₀ hb] at hi2
  have g1 := hgrid i (Finset.mem_range.2 (by omega))
  have g2 := hgrid (i + 1) (Finset.mem_range.2 (by omega))
  push_cast at g2
  have m1 : (N.count (i * b) ω : ℝ) ≤ N.count s ω := by
    exact_mod_cast N.mono ω (by positivity) hA
  have m2 : (N.count s ω : ℝ) ≤ N.count (((i : ℝ) + 1) * b) ω := by
    exact_mod_cast N.mono ω hs0 hB.le
  rw [abs_lt] at g1 g2 ⊢
  constructor <;> nlinarith

lemma main_fixed {T γ ε : ℝ} (hT : 0 < T) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 T,
      (n : ℝ) ^ γ * |(N.count ((n : ℝ) * t) ω : ℝ) / n - t| ≤ ε := by
  set bb : ℕ → ℝ := fun n => ε / 2 * (n : ℝ) ^ (1 - γ) with hbb
  set G : ℕ → Set Ω := fun n => if 1 ≤ n then
      ⋃ i ∈ Finset.range (⌈(n : ℝ) * T / bb n⌉₊ + 2),
        {ω | bb n ≤ |(N.count (i * bb n) ω : ℝ) - i * bb n|} else ∅ with hGdef
  set c : ℝ := ε ^ 2 / (16 * (T + ε)) with hcdef
  set β : ℝ := 1 - 2 * γ with hβdef
  set C : ℝ := 2 * T / ε + 3 with hCdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hc : 0 < c := by rw [hcdef]; positivity
  have hC : 0 < C := by rw [hCdef]; positivity
  have hb : ∀ n : ℕ, 1 ≤ n → 0 < bb n := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hbb]; positivity
  have hb1 : ∀ n : ℕ, 1 ≤ n → ε / 2 ≤ bb n := by
    intro n hn
    have : (1 : ℝ) ≤ (n : ℝ) ^ (1 - γ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
    simp only [hbb]; nlinarith
  have hbn : ∀ n : ℕ, 1 ≤ n → bb n ≤ ε / 2 * n := by
    intro n hn
    have : (n : ℝ) ^ (1 - γ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    rw [Real.rpow_one] at this
    simp only [hbb]; nlinarith
  have hG : ∀ n, P (G n) ≤
      ENNReal.ofReal (2 * C * ((n : ℝ) * Real.exp (-(c * (n : ℝ) ^ β)))) := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [hGdef, if_pos hn]
      refine (measure_biUnion_finset_le _ _).trans ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      set b := bb n with hbdef
      have hbp := hb n hn
      set K := ⌈(n : ℝ) * T / b⌉₊ with hKdef
      have hK : (K : ℝ) ≤ n * T / b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hnTb : n * T / b * b = n * T := div_mul_cancel₀ _ hbp.ne'
      set X := ((K : ℝ) + 1) * b with hXdef
      have hX : X ≤ n * (T + ε) := by
        have := hbn n hn
        have h1 : (K : ℝ) * b ≤ (n * T / b + 1) * b := mul_le_mul_of_nonneg_right hK hbp.le
        rw [add_mul, hnTb, one_mul] at h1
        rw [hXdef]; nlinarith
      have hbX : b ≤ X := by
        rw [hXdef]; have : (0 : ℝ) ≤ K := Nat.cast_nonneg _; nlinarith
      have hsq : (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ (1 - γ) = n * (n : ℝ) ^ β := by
        have e : (n : ℝ) * (n : ℝ) ^ β = (n : ℝ) ^ ((1 : ℝ) + β) := by
          rw [Real.rpow_add hn0, Real.rpow_one]
        rw [e, ← Real.rpow_add hn0]; congr 1; rw [hβdef]; ring
      have hexpo : c * (n : ℝ) ^ β ≤ b ^ 2 / (4 * X) := by
        have hXp : 0 < X := lt_of_lt_of_le hbp hbX
        rw [le_div_iff₀ (by positivity)]
        have hb2 : b ^ 2 = ε ^ 2 / 4 * (n * (n : ℝ) ^ β) := by
          rw [hbdef, hbb, ← hsq]; ring
        rw [hb2, hcdef]
        have hnb : 0 ≤ (n : ℝ) ^ β := by positivity
        have key : ε ^ 2 / (16 * (T + ε)) * (n : ℝ) ^ β * (4 * X) ≤
            ε ^ 2 / (16 * (T + ε)) * (n : ℝ) ^ β * (4 * (n * (T + ε))) := by
          apply mul_le_mul_of_nonneg_left (by linarith); positivity
        refine key.trans (le_of_eq ?_)
        field_simp
        ring
      have hterm : ∀ i ∈ Finset.range (K + 2),
          P {ω | b ≤ |(N.count (i * b) ω : ℝ) - i * b|} ≤
            ENNReal.ofReal (2 * Real.exp (-(c * (n : ℝ) ^ β))) := by
        intro i hi
        have hi' : (i : ℝ) ≤ K + 1 := by
          have := Finset.mem_range.1 hi
          have : i ≤ K + 1 := by omega
          exact_mod_cast this
        refine (tail_two N (by positivity) ?_ hbp hbX).trans
          (ENNReal.ofReal_le_ofReal ?_)
        · rw [hXdef]; exact mul_le_mul_of_nonneg_right hi' hbp.le
        · have := Real.exp_le_exp.2 (neg_le_neg hexpo)
          linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hK2 : ((K + 2 : ℕ) : ℝ) ≤ C * n := by
        push_cast
        have h1 : n * T / b ≤ 2 * T / ε * n := by
          rw [div_le_iff₀ hbp]
          have := hb1 n hn
          have : 2 * T / ε * n * (ε / 2) = n * T := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left (hb1 n hn)
            (show (0 : ℝ) ≤ 2 * T / ε * n by positivity)]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [hCdef]; nlinarith
      have he : 0 ≤ Real.exp (-(c * (n : ℝ) ^ β)) := (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_right hK2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-(c * (n : ℝ) ^ β)))
      nlinarith
    · simp only [hGdef, if_neg hn, measure_empty]
      exact zero_le
  have hsum : ∑' n, P (G n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hG)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_stretched hc hβ).mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n hnG hn t ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [hGdef, if_pos hn, mem_iUnion, not_exists, mem_ofPred_eq, not_le] at hnG
  have hgrid : ∀ i ∈ Finset.range (⌈(n : ℝ) * T / bb n⌉₊ + 2),
      |(N.count (i * bb n) ω : ℝ) - i * bb n| < bb n := fun i hi => hnG i hi
  have hd := det_bound N (hb n hn) ω hgrid (s := n * t) (by nlinarith [ht.1])
    (mul_le_mul_of_nonneg_left ht.2 hn0.le)
  have e1 : (N.count ((n : ℝ) * t) ω : ℝ) / n - t = ((N.count ((n : ℝ) * t) ω : ℝ) - n * t) / n := by
    field_simp
  rw [e1, abs_div, abs_of_pos hn0]
  have hpow : (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) = n := by
    rw [← Real.rpow_add hn0]; simp
  have hg : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 _
  rw [mul_div_assoc', div_le_iff₀ hn0]
  have : (n : ℝ) ^ γ * |(N.count ((n : ℝ) * t) ω : ℝ) - n * t| ≤ (n : ℝ) ^ γ * (2 * bb n) :=
    mul_le_mul_of_nonneg_left hd.le hg.le
  have e2 : (n : ℝ) ^ γ * (2 * bb n) = ε * n := by
    simp only [hbb]
    rw [show (n : ℝ) ^ γ * (2 * (ε / 2 * (n : ℝ) ^ (1 - γ))) =
      ε * ((n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ)) by ring, hpow]
  linarith

theorem lemma6 (T : ℝ) :
    ∀ᵐ ω ∂P, ∀ γ ∈ Ico (0 : ℝ) (1 / 2), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 T,
      (n : ℝ) ^ γ * |(N.count ((n : ℝ) * t) ω : ℝ) / n - t| ≤ ε := by
  set T' := max T 1 with hT'def
  have hT' : 0 < T' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hγm0 : ∀ m : ℕ, 0 ≤ 1 / 2 - 1 / ((m : ℝ) + 3) := by
    intro m
    have : 1 / ((m : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    linarith
  have hγm1 : ∀ m : ℕ, 1 / 2 - 1 / ((m : ℝ) + 3) < 1 / 2 := by
    intro m
    have : 0 < 1 / ((m : ℝ) + 3) := by positivity
    linarith
  have h := ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun k : ℕ =>
    main_fixed N (T := T') (γ := 1 / 2 - 1 / ((m : ℝ) + 3)) (ε := 1 / ((k : ℝ) + 1)) hT'
      (hγm0 m) (hγm1 m) (by positivity)
  filter_upwards [h] with ω hω γ hγ ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hγ.2)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m k, eventually_ge_atTop 1] with n hn hn1 t ht
  have hle := hn t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  have hγm : γ ≤ 1 / 2 - 1 / ((m : ℝ) + 3) := by
    have : 1 / ((m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hpow : (n : ℝ) ^ γ ≤ (n : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hγm
  calc (n : ℝ) ^ γ * |(N.count ((n : ℝ) * t) ω : ℝ) / n - t|
      ≤ (n : ℝ) ^ (1 / 2 - 1 / ((m : ℝ) + 3)) * |(N.count ((n : ℝ) * t) ω : ℝ) / n - t| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ ≤ 1 / ((k : ℝ) + 1) := hle
    _ ≤ ε := hk.le

end UnknownLoads.Refined.L6


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UnknownLoads.Refined.PU

open UnknownLoads.Refined.L6

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (N : BesbesZeevi.Parametric.PoissonProcess Ω P)

lemma meas_incr (s t : ℝ) : Measurable (fun ω => N.count t ω - N.count s ω) :=
  (N.measurable t).sub (N.measurable s)

lemma incr_law_eq {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (S : Set ℕ) :
    P {ω | N.count (a + δ) ω - N.count a ω ∈ S} = P {ω | N.count δ ω ∈ S} := by
  have h1 := N.incrementLaw a (a + δ) ha (by linarith)
  have h2 := count_law N hδ
  have e : (⟨a + δ - a, sub_nonneg.mpr (by linarith)⟩ : ℝ≥0) = δ.toNNReal := by
    ext; simp [hδ]
  rw [e] at h1
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have m1 := Measure.map_apply (meas_incr N a (a + δ)) hS (μ := P)
  have m2 := Measure.map_apply (N.measurable δ) hS (μ := P)
  rw [h1] at m1; rw [h2] at m2
  rw [show {ω | N.count (a + δ) ω - N.count a ω ∈ S} =
      (fun ω => N.count (a + δ) ω - N.count a ω) ⁻¹' S from rfl,
    show {ω | N.count δ ω ∈ S} = (fun ω => N.count δ ω) ⁻¹' S from rfl, ← m1, ← m2]

lemma two_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    P {ω | 2 ≤ N.count δ ω} ≤ ENNReal.ofReal (Real.exp 1 * δ ^ 2) := by
  have hθ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h := tail_upper N hδ.le (θ := Real.log (1 / δ)) (b := 2 - δ) hθ
  have hset : {ω | 2 ≤ N.count δ ω} = {ω | δ + (2 - δ) ≤ (N.count δ ω : ℝ)} := by
    ext ω; simp only [mem_setOf_eq, add_sub_cancel]; norm_cast
  rw [hset]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : Real.exp (Real.log (1 / δ)) = 1 / δ := Real.exp_log (by positivity)
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [he, hlog]
  have : δ * (1 / δ - 1) - -Real.log δ * (δ + (2 - δ)) = (1 - δ) + 2 * Real.log δ := by
    field_simp; ring
  rw [this, Real.exp_add, show 2 * Real.log δ = Real.log (δ ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.2 (by linarith)

theorem unit_jumps :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ y ∈ Ico 0 x, N.count x ω ≤ N.count y ω + 1 := by
  suffices h : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ x ∈ Ioc (0 : ℝ) M, ∃ y ∈ Ico 0 x,
      N.count x ω ≤ N.count y ω + 1 by
    filter_upwards [ae_all_iff.2 h] with ω hω x hx
    exact hω ⌈x⌉₊ x ⟨hx, Nat.le_ceil x⟩
  intro M
  rw [ae_iff]
  set B := {ω | ¬ ∀ x ∈ Ioc (0 : ℝ) M, ∃ y ∈ Ico 0 x, N.count x ω ≤ N.count y ω + 1} with hB
  have key : ∀ m : ℕ, M + 1 ≤ m → P B ≤ ENNReal.ofReal (Real.exp 1 * (M : ℝ) ^ 2 / m) := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
                                 linarith
    set δ : ℝ := (M : ℝ) / m with hδ
    have hMm : (M : ℝ) < m := by exact_mod_cast (by omega : M < m)
    have hδ1 : δ < 1 := by rw [hδ, div_lt_one hm0]; exact hMm
    by_cases hM0 : M = 0
    · have : B = ∅ := by
        ext ω; simp only [hB, mem_setOf_eq, mem_empty_iff_false, iff_false, not_not]
        intro x hx; exfalso; have := hx.2; rw [hM0] at this; simp at this; linarith [hx.1]
      rw [this]; simp
    have hδ0 : 0 < δ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hM0) hm0
    have hsub : B ⊆ ⋃ i ∈ Finset.range m,
        {ω | 2 ≤ N.count ((i : ℝ) * δ + δ) ω - N.count ((i : ℝ) * δ) ω} := by
      intro ω hω
      simp only [hB, mem_setOf_eq, not_forall, not_exists, not_and, not_le, exists_prop] at hω
      obtain ⟨x, hx, hbad⟩ := hω
      set k := ⌈x / δ⌉₊ with hk
      have hxδ : 0 < x / δ := div_pos hx.1 hδ0
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by
        intro h0; rw [hk, Nat.ceil_eq_zero] at h0; linarith)
      have hkm : k ≤ m := by
        rw [hk, Nat.ceil_le]
        rw [div_le_iff₀ hδ0, hδ, mul_div_cancel₀ _ hm0.ne']; exact hx.2
      have hk_le : x / δ ≤ k := Nat.le_ceil _
      have hk_lt : (k : ℝ) < x / δ + 1 := Nat.ceil_lt_add_one hxδ.le
      simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq]
      refine ⟨k - 1, by omega, ?_⟩
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hcast]
      have hy0 : 0 ≤ ((k : ℝ) - 1) * δ := mul_nonneg (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith) hδ0.le
      have hyx : ((k : ℝ) - 1) * δ < x := by
        have := (lt_div_iff₀ hδ0).1 (show (k : ℝ) - 1 < x / δ by linarith)
        linarith
      have hxk : x ≤ ((k : ℝ) - 1) * δ + δ := by
        have := (div_le_iff₀ hδ0).1 hk_le; linarith
      have h1 := hbad _ ⟨hy0, hyx⟩
      have h2 := N.mono ω hx.1.le hxk
      omega
    calc P B ≤ ∑ i ∈ Finset.range m,
          P {ω | 2 ≤ N.count ((i : ℝ) * δ + δ) ω - N.count ((i : ℝ) * δ) ω} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _i ∈ Finset.range m, ENNReal.ofReal (Real.exp 1 * δ ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          have := incr_law_eq N (a := (i : ℝ) * δ) (by positivity) hδ0.le {k | 2 ≤ k}
          simp only [mem_setOf_eq] at this
          rw [this]; exact two_le N hδ0 hδ1
      _ = ENNReal.ofReal (Real.exp 1 * (M : ℝ) ^ 2 / m) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hδ]; field_simp
  apply le_antisymm _ (zero_le)
  have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp 1 * (M : ℝ) ^ 2 / m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨M + 1, key⟩)

end UnknownLoads.Refined.PU


open UnknownLoads.Refined.PU in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : BesbesZeevi.Parametric.PoissonProcess Ω P) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, 0 < x → ∃ y ∈ Set.Ico 0 x, N.count x ω ≤ N.count y ω + 1 :=
  unit_jumps N
