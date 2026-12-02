-- Prove2me | solution 1 for UnknownLoads.Refined.poisson_points_generic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:52:53.504386+00:00
-- url     : https://prove2.me/submissions/6547b5c7-b267-4dd2-9769-30bee788fb91

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction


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


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace UnknownLoads.Refined.PG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  (N : BesbesZeevi.Parametric.PoissonProcess Ω P)

lemma meas_incr (s t : ℝ) : Measurable (fun ω => N.count t ω - N.count s ω) :=
  (N.measurable t).sub (N.measurable s)

/-- The increment over `(a, a + δ]` is independent of finitely many counts in `[0, a]`. -/
lemma fin_indep {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Icc 0 a) :
    Indep (⨆ x ∈ S, MeasurableSpace.comap (fun ω => N.count x ω) inferInstance)
      (MeasurableSpace.comap (fun ω => N.count (a + δ) ω - N.count a ω) inferInstance) P := by
  set S' : Finset ℝ := insert 0 (insert a S) with hS'
  have hS'mem : ∀ x ∈ S', x ∈ Icc 0 a := by
    intro x hx
    simp only [hS', Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, ha⟩
    · exact ⟨ha, le_rfl⟩
    · exact hS x hx
  set K := S'.card with hK
  have hKpos : 0 < K := Finset.card_pos.2 ⟨0, by simp [hS']⟩
  set e := S'.orderEmbOfFin hK.symm with he
  set E : ℕ → ℝ := fun i => if h : i < K then e ⟨i, h⟩ else a with hE
  have hEmem : ∀ i, E i ∈ Icc 0 a := by
    intro i
    simp only [hE]
    split_ifs with h
    · exact hS'mem _ (Finset.orderEmbOfFin_mem S' hK.symm _)
    · exact ⟨ha, le_rfl⟩
  have hE0 : E 0 = 0 := by
    simp only [hE, dif_pos hKpos]
    rw [Finset.orderEmbOfFin_zero hK.symm hKpos]
    exact le_antisymm (Finset.min'_le _ _ (by simp [hS']))
      (hS'mem _ (Finset.min'_mem _ _)).1
  have hElast : E (K - 1) = a := by
    simp only [hE, dif_pos (show K - 1 < K by omega)]
    rw [Finset.orderEmbOfFin_last hK.symm hKpos]
    exact le_antisymm (hS'mem _ (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ (by simp [hS']))
  have hEmono : Monotone E := by
    intro i j hij
    simp only [hE]
    split_ifs with h1 h2 h2
    · exact e.monotone (Fin.mk_le_mk.2 hij)
    · exact (hS'mem _ (Finset.orderEmbOfFin_mem S' hK.symm _)).2
    · omega
    · exact le_rfl
  have hEstrict : ∀ i, i + 1 < K → E i < E (i + 1) := by
    intro i hi
    simp only [hE, dif_pos hi, dif_pos (show i < K by omega)]
    exact e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
  set t : Fin (K + 1) → ℝ := fun i => if (i : ℕ) < K then E i else a + δ with ht
  have ht0 : t 0 = 0 := by simp [ht, hKpos, hE0]
  have hinc : ∀ i : Fin K, t (Fin.castSucc i) < t i.succ := by
    intro i
    simp only [ht, Fin.coe_castSucc, Fin.val_succ, if_pos i.2]
    split_ifs with h
    · exact hEstrict _ h
    · linarith [(hEmem i).2]
  have hI := N.independent K t (by rw [ht0]) hinc
  set incr : Fin K → Ω → ℕ := fun i ω => N.count (t i.succ) ω - N.count (t (Fin.castSucc i)) ω
    with hincr
  have hmid : ∀ (i : ℕ) (hi : i + 1 < K) (ω : Ω),
      incr ⟨i, by omega⟩ ω = N.count (E (i + 1)) ω - N.count (E i) ω := by
    intro i hi ω
    simp only [hincr, ht, Fin.succ_mk, Fin.castSucc_mk, if_pos hi, if_pos (show i < K by omega)]
  set last : Fin K := ⟨K - 1, by omega⟩ with hlast
  have hlastv : ∀ ω, incr last ω = N.count (a + δ) ω - N.count a ω := by
    intro ω
    simp only [hincr, ht, hlast, Fin.succ_mk, Fin.castSucc_mk,
      if_neg (show ¬ (K - 1 + 1 < K) by omega), if_pos (show K - 1 < K by omega), hElast]
  set I : Finset (Fin K) := Finset.univ.erase last with hIdef
  set J : Finset (Fin K) := {last} with hJdef
  have hIJ := hI.indepFun_finset I J (by simp [hIdef, hJdef]) (fun i => meas_incr N _ _)
  rw [IndepFun_iff_Indep] at hIJ
  refine indep_of_indep_of_le hIJ ?_ ?_
  · refine iSup₂_le (fun x hx => ?_)
    apply Measurable.comap_le
    have hxS' : x ∈ (S' : Set ℝ) := by simp [hS', hx]
    rw [← Finset.range_orderEmbOfFin S' hK.symm] at hxS'
    obtain ⟨j, rfl⟩ := hxS'
    have hj : (j : ℕ) < K := j.2
    set h : (I → ℕ) → ℕ := fun v => ∑ i ∈ Finset.range j, (if hi : i + 1 < K then
      v ⟨⟨i, by omega⟩, by simp [hIdef, hlast, Fin.ext_iff]; omega⟩ else 0) with hh
    have hfeq : (fun ω => N.count (e j) ω) = h ∘ (fun ω (i : I) => incr i ω) := by
      funext ω
      simp only [hh, Function.comp]
      have hmono : Monotone (fun i => N.count (E i) ω) := fun i i' hii' =>
        N.mono ω (hEmem i).1 (hEmono hii')
      have := Finset.sum_range_tsub hmono j
      simp only [hE0, N.zero, tsub_zero] at this
      have hEj : E j = e j := by simp [hE, dif_pos hj]
      rw [← hEj, ← this]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i + 1 < K := by have := Finset.mem_range.1 hi; omega
      rw [dif_pos hi', hmid i hi']
    rw [hfeq]
    exact (Measurable.of_discrete).comp (comap_measurable _)
  · apply Measurable.comap_le
    have : (fun ω => N.count (a + δ) ω - N.count a ω) =
        (fun v : J → ℕ => v ⟨last, by simp [hJdef]⟩) ∘ (fun ω (i : J) => incr i ω) := by
      funext ω; simp only [Function.comp]; rw [hlastv]
    rw [this]
    exact (measurable_pi_apply _).comp (comap_measurable _)

variable (a : ℝ) in
/-- The σ-algebra of the path on `[0, a]`. -/
def past : MeasurableSpace Ω :=
  ⨆ x ∈ Icc 0 a, MeasurableSpace.comap (fun ω => N.count x ω) inferInstance

lemma past_le (a : ℝ) : past N a ≤ mΩ :=
  iSup₂_le (fun x _ => (N.measurable x).comap_le)

lemma past_indep {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    Indep (past N a)
      (MeasurableSpace.comap (fun ω => N.count (a + δ) ω - N.count a ω) inferInstance) P := by
  haveI := N.prob
  set m : {S : Finset ℝ // ∀ x ∈ S, x ∈ Icc 0 a} → MeasurableSpace Ω :=
    fun S => ⨆ x ∈ S.1, MeasurableSpace.comap (fun ω => N.count x ω) inferInstance with hm
  have heq : past N a = ⨆ S, m S := by
    apply le_antisymm
    · refine iSup₂_le (fun x hx => ?_)
      refine le_iSup_of_le ⟨{x}, by simpa using hx⟩ ?_
      exact le_iSup₂_of_le x (Finset.mem_singleton_self x) le_rfl
    · refine iSup_le (fun S => iSup₂_le (fun x hx => ?_))
      exact le_iSup₂_of_le (f := fun x (_ : x ∈ Icc 0 a) =>
        MeasurableSpace.comap (fun ω => N.count x ω) inferInstance) x (S.2 x hx) le_rfl
  rw [heq]
  refine indep_iSup_of_directed_le (fun S => fin_indep N ha hδ S.1 S.2)
    (fun S => iSup₂_le (fun x _ => (N.measurable x).comap_le)) (meas_incr N _ _).comap_le ?_
  intro S T
  refine ⟨⟨S.1 ∪ T.1, fun x hx => ?_⟩, ?_, ?_⟩
  · rcases Finset.mem_union.1 hx with h | h
    · exact S.2 x h
    · exact T.2 x h
  · exact iSup₂_le (fun x hx => le_iSup₂_of_le (f := fun x (_ : x ∈ S.1 ∪ T.1) =>
      MeasurableSpace.comap (fun ω => N.count x ω) inferInstance) x
      (Finset.mem_union_left _ hx) le_rfl)
  · exact iSup₂_le (fun x hx => le_iSup₂_of_le (f := fun x (_ : x ∈ S.1 ∪ T.1) =>
      MeasurableSpace.comap (fun ω => N.count x ω) inferInstance) x
      (Finset.mem_union_right _ hx) le_rfl)

/-- `A ⊥ B` and `(A ⊔ B) ⊥ C` give `B ⊥ (A ⊔ C)`. -/
lemma indep_comb [IsProbabilityMeasure P] {A B C : MeasurableSpace Ω} (hA : A ≤ mΩ)
    (hB : B ≤ mΩ) (hC : C ≤ mΩ) (hAB : Indep A B P) (hABC : Indep (A ⊔ B) C P) :
    Indep B (A ⊔ C) P := by
  set p2 : Set (Set Ω) := {s | ∃ a c, MeasurableSet[A] a ∧ MeasurableSet[C] c ∧ s = a ∩ c}
    with hp2
  have hpi : IsPiSystem p2 := by
    rintro _ ⟨a, c, ha, hc, rfl⟩ _ ⟨a', c', ha', hc', rfl⟩ _
    exact ⟨a ∩ a', c ∩ c', ha.inter ha', hc.inter hc', by ext; simp; tauto⟩
  have hgen : A ⊔ C = MeasurableSpace.generateFrom p2 := by
    apply le_antisymm
    · refine sup_le (fun s hs => ?_) (fun s hs => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨s, univ, hs, @MeasurableSet.univ Ω C, by simp⟩
      · exact MeasurableSpace.measurableSet_generateFrom ⟨univ, s, @MeasurableSet.univ Ω A, hs, by simp⟩
    · refine MeasurableSpace.generateFrom_le (fun s hs => ?_)
      obtain ⟨a, c, ha, hc, rfl⟩ := hs
      exact (le_sup_left (b := C) _ ha).inter (le_sup_right (a := A) _ hc)
  refine IndepSets.indep hB (sup_le hA hC) (@MeasurableSpace.isPiSystem_measurableSet Ω B) hpi
    (@MeasurableSpace.generateFrom_measurableSet Ω B).symm hgen ?_
  rw [IndepSets_iff]
  rintro b _ hb ⟨a, c, ha, hc, rfl⟩
  have h1 := (Indep_iff _ _ _).1 hABC (a ∩ b) c
    ((le_sup_left (b := B) _ ha).inter (le_sup_right (a := A) _ hb)) hc
  have h2 := (Indep_iff _ _ _).1 hAB a b ha hb
  have h3 := (Indep_iff _ _ _).1 hABC a c (le_sup_left (b := B) _ ha) hc
  calc P (b ∩ (a ∩ c)) = P (a ∩ b ∩ c) := by congr 1; ext; simp; tauto
    _ = P (a ∩ b) * P c := h1
    _ = P b * (P a * P c) := by rw [h2]; ring
    _ = P b * P (a ∩ c) := by rw [h3]

/-! ### Step functions, crossing epochs and points (generic) -/

structure StepFn (f : ℝ → ℕ) (T : ℝ) : Prop where
  zero : f 0 = 0
  mono : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → f s ≤ f t
  right : ∀ τ, 0 ≤ τ → τ < T → ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ T → f r = f τ

noncomputable def crossT (f : ℝ → ℕ) (T : ℝ) (k : ℕ) : ℝ := sInf {t | t ∈ Icc 0 T ∧ k ≤ f t}

lemma crossT_nonneg (f : ℝ → ℕ) (T : ℝ) (k : ℕ) : 0 ≤ crossT f T k :=
  Real.sInf_nonneg (fun _ hx => hx.1.1)

lemma cross_spec {f : ℝ → ℕ} {T : ℝ} (hf : StepFn f T) {k : ℕ} (hk : 1 ≤ k)
    (hkT : k ≤ f T) (hT : 0 ≤ T) :
    crossT f T k ∈ Ioc 0 T ∧ ∀ t ∈ Icc 0 T, (k ≤ f t ↔ crossT f T k ≤ t) := by
  set S := {t | t ∈ Icc 0 T ∧ k ≤ f t} with hS
  have hTS : T ∈ S := ⟨⟨hT, le_rfl⟩, hkT⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set e := crossT f T k with he
  have heT : e ≤ T := csInf_le hbdd hTS
  have he0 : 0 ≤ e := le_csInf ⟨T, hTS⟩ (fun t ht => ht.1.1)
  have hfe : k ≤ f e := by
    rcases lt_or_eq_of_le heT with hlt | heq
    · obtain ⟨δ, hδ, hc⟩ := hf.right e he0 hlt
      have hδ' : e < e + min δ (T - e) := by
        have := lt_min hδ (sub_pos.mpr hlt); linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨T, hTS⟩ hδ'
      have hre : e ≤ r := csInf_le hbdd hrS
      rw [← hc r ⟨hre, lt_of_lt_of_le hr (by linarith [min_le_left δ (T - e)])⟩ hrS.1.2]
      exact hrS.2
    · rw [heq]; exact hkT
  have hiff : ∀ t ∈ Icc 0 T, (k ≤ f t ↔ e ≤ t) := by
    intro t ht
    constructor
    · intro h; exact csInf_le hbdd ⟨ht, h⟩
    · intro h; exact hfe.trans (hf.mono e t he0 h ht.2)
  refine ⟨⟨?_, heT⟩, hiff⟩
  rcases lt_or_eq_of_le he0 with h | h
  · exact h
  · exfalso
    rw [← h, hf.zero] at hfe
    omega

noncomputable def pt (cnt : ℝ → ℕ) (j : ℕ) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ j ≤ cnt x}

lemma pt_nonneg (cnt : ℝ → ℕ) (j : ℕ) : 0 ≤ pt cnt j := Real.sInf_nonneg (fun _ hx => hx.1)

lemma pt_spec {cnt : ℝ → ℕ} (h0 : cnt 0 = 0) (hmono : ∀ a b, 0 ≤ a → a ≤ b → cnt a ≤ cnt b)
    (hright : ∀ a, 0 ≤ a → ∃ δ > 0, ∀ r ∈ Ico a (a + δ), cnt r = cnt a)
    {j : ℕ} (hj : 1 ≤ j) {X : ℝ} (hX : 0 ≤ X) (hjX : j ≤ cnt X) :
    0 < pt cnt j ∧ pt cnt j ≤ X ∧ j ≤ cnt (pt cnt j) ∧ ∀ x ∈ Ico 0 (pt cnt j), cnt x < j := by
  set S := {x : ℝ | 0 ≤ x ∧ j ≤ cnt x} with hS
  have hXS : X ∈ S := ⟨hX, hjX⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hyX : pt cnt j ≤ X := csInf_le hbdd hXS
  have hy0 : 0 ≤ pt cnt j := le_csInf ⟨X, hXS⟩ (fun x hx => hx.1)
  have hjy : j ≤ cnt (pt cnt j) := by
    obtain ⟨δ, hδ, hc⟩ := hright _ hy0
    obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨X, hXS⟩ (show pt cnt j < pt cnt j + δ by linarith)
    have hre : pt cnt j ≤ r := csInf_le hbdd hrS
    rw [← hc r ⟨hre, hr⟩]; exact hrS.2
  have hbelow : ∀ x ∈ Ico 0 (pt cnt j), cnt x < j := by
    intro x hx
    by_contra h
    push Not at h
    have := csInf_le hbdd (show x ∈ S from ⟨hx.1, h⟩)
    exact absurd hx.2 (not_lt.2 this)
  refine ⟨?_, hyX, hjy, hbelow⟩
  rcases lt_or_eq_of_le hy0 with h | h
  · exact h
  · exfalso; rw [← h, h0] at hjy; omega

lemma cnt_right (ω : Ω) (a : ℝ) (ha : 0 ≤ a) :
    ∃ δ > 0, ∀ r ∈ Ico a (a + δ), N.count r ω = N.count a ω := by
  have hev : ∀ᶠ x in 𝓝[≥] a, N.count x ω = N.count a ω := by
    have : Tendsto (fun s => N.count s ω) (𝓝[≥] a) (𝓝 (N.count a ω)) :=
      N.rightContinuous ω a ha
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  refine ⟨u - a, sub_pos.mpr hu, fun r hr => hsub ⟨hr.1, by linarith [hr.2]⟩⟩

lemma stepN (ω : Ω) (a : ℝ) : StepFn (fun x => N.count x ω) a :=
  ⟨N.zero ω, fun s t hs hst _ => N.mono ω hs hst, fun τ hτ _ => by
    obtain ⟨δ, hδ, h⟩ := cnt_right N ω τ hτ
    exact ⟨δ, hδ, fun r hr _ => h r hr⟩⟩

/-- On `{j ≤ N(a)}` the truncated crossing epoch is the point. -/
lemma crossT_eq_pt (ω : Ω) {a : ℝ} (ha : 0 ≤ a) {i : ℕ} (hi : 1 ≤ i) (hia : i ≤ N.count a ω) :
    crossT (fun x => N.count x ω) a i = pt (fun x => N.count x ω) i := by
  obtain ⟨hc, hiff⟩ := cross_spec (stepN N ω a) hi hia ha
  obtain ⟨hp0, hpa, hpj, -⟩ := pt_spec (N.zero ω) (fun a b ha hab => N.mono ω ha hab)
    (cnt_right N ω) hi ha hia
  apply le_antisymm
  · exact (hiff _ ⟨hp0.le, hpa⟩).1 hpj
  · exact csInf_le ⟨0, fun x hx => hx.1⟩ ⟨hc.1.le, (hiff _ ⟨hc.1.le, hc.2⟩).2 le_rfl⟩

/-! ### Measurability -/

lemma crossT_meas {m : MeasurableSpace Ω} (f : Ω → ℝ → ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ ω, StepFn (f ω) a) (hm : ∀ x ∈ Icc 0 a, Measurable[m] (fun ω => f ω x)) (k : ℕ) :
    Measurable[m] (fun ω => crossT (f ω) a k) := by
  apply measurable_of_Iic
  intro v
  rcases lt_or_ge v 0 with hv | hv
  · have : (fun ω => crossT (f ω) a k) ⁻¹' Iic v = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hv (crossT_nonneg _ _ _)
    rw [this]; exact MeasurableSet.empty
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have : (fun ω => crossT (f ω) a k) ⁻¹' Iic v = univ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      have : crossT (f ω) a k = 0 := by
        apply le_antisymm _ (crossT_nonneg _ _ _)
        exact csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨⟨le_rfl, ha⟩, by omega⟩
      rw [this]; exact hv
    rw [this]; exact MeasurableSet.univ
  have : (fun ω => crossT (f ω) a k) ⁻¹' Iic v =
      {ω | f ω a < k} ∪ {ω | k ≤ f ω (min v a)} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq]
    by_cases hka : k ≤ f ω a
    · obtain ⟨hc, hiff⟩ := cross_spec (hf ω) hk hka ha
      have hmin : min v a ∈ Icc 0 a := ⟨le_min hv ha, min_le_right _ _⟩
      rw [hiff _ hmin]
      constructor
      · intro h; right; exact le_min h hc.2
      · rintro (h | h)
        · omega
        · exact h.trans (min_le_left _ _)
    · have hempty : {t | t ∈ Icc 0 a ∧ k ≤ f ω t} = ∅ := by
        ext t; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro ht; exact lt_of_le_of_lt ((hf ω).mono t a ht.1 ht.2 le_rfl) (not_le.1 hka)
      have : crossT (f ω) a k = 0 := by unfold crossT; rw [hempty, Real.sInf_empty]
      rw [this]
      exact ⟨fun _ => Or.inl (not_le.1 hka), fun _ => hv⟩
  rw [this]
  refine MeasurableSet.union ?_ ?_
  · exact hm a ⟨ha, le_rfl⟩ (MeasurableSet.of_discrete (s := {x : ℕ | x < k}))
  · exact hm _ ⟨le_min hv ha, min_le_right _ _⟩ (MeasurableSet.of_discrete (s := {x : ℕ | k ≤ x}))

lemma pt_meas {m : MeasurableSpace Ω} (cnt : Ω → ℝ → ℕ) (h0 : ∀ ω, cnt ω 0 = 0)
    (hmono : ∀ ω a b, 0 ≤ a → a ≤ b → cnt ω a ≤ cnt ω b)
    (hright : ∀ ω a, 0 ≤ a → ∃ δ > 0, ∀ r ∈ Ico a (a + δ), cnt ω r = cnt ω a)
    (hm : ∀ x, 0 ≤ x → Measurable[m] (fun ω => cnt ω x))
    (j : ℕ) : Measurable[m] (fun ω => pt (fun x => cnt ω x) j) := by
  apply measurable_of_Iic
  intro v
  rcases lt_or_ge v 0 with hv | hv
  · have : (fun ω => pt (fun x => cnt ω x) j) ⁻¹' Iic v = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hv (pt_nonneg _ _)
    rw [this]; exact MeasurableSet.empty
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have : (fun ω => pt (fun x => cnt ω x) j) ⁻¹' Iic v = univ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      have : pt (fun x => cnt ω x) j = 0 := by
        apply le_antisymm _ (pt_nonneg _ _)
        exact csInf_le ⟨0, fun x hx => hx.1⟩ ⟨le_rfl, by omega⟩
      rw [this]; exact hv
    rw [this]; exact MeasurableSet.univ
  have : (fun ω => pt (fun x => cnt ω x) j) ⁻¹' Iic v =
      (⋂ k : ℕ, {ω | cnt ω k < j}) ∪ {ω | j ≤ cnt ω v} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_iInter, mem_setOf_eq]
    by_cases hr : ∃ X, 0 ≤ X ∧ j ≤ cnt ω X
    · obtain ⟨X, hX, hjX⟩ := hr
      obtain ⟨hp0, -, hpj, hbel⟩ := pt_spec (h0 ω) (hmono ω) (hright ω) hj hX hjX
      have hnot : ¬ ∀ k : ℕ, cnt ω k < j := by
        intro h
        have h1 := h ⌈X⌉₊
        have h2 := hmono ω _ _ hX (Nat.le_ceil X)
        omega
      constructor
      · intro h; right; exact hpj.trans (hmono ω _ _ hp0.le h)
      · rintro (h | h)
        · exact absurd h hnot
        · by_contra hc; push Not at hc
          exact absurd h (not_le.2 (hbel v ⟨hv, hc⟩))
    · push Not at hr
      have hempty : {x : ℝ | 0 ≤ x ∧ j ≤ cnt ω x} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        exact hr x
      have : pt (fun x => cnt ω x) j = 0 := by unfold pt; rw [hempty, Real.sInf_empty]
      rw [this]
      exact ⟨fun _ => Or.inl (fun k => hr k k.cast_nonneg), fun _ => hv⟩
  rw [this]
  refine MeasurableSet.union (MeasurableSet.iInter (fun k => ?_)) ?_
  · exact hm k k.cast_nonneg (MeasurableSet.of_discrete (s := {x : ℕ | x < j}))
  · exact hm v hv (MeasurableSet.of_discrete (s := {x : ℕ | j ≤ x}))

/-! ### The cell argument -/

lemma one_le_bd {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    P {ω | 1 ≤ N.count δ ω} ≤ ENNReal.ofReal (Real.exp 1 * δ) := by
  have hθ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have h := L6.tail_upper N hδ.le (θ := Real.log (1 / δ)) (b := 1 - δ) hθ
  have hset : {ω | 1 ≤ N.count δ ω} = {ω | δ + (1 - δ) ≤ (N.count δ ω : ℝ)} := by
    ext ω; simp only [mem_setOf_eq, add_sub_cancel]; norm_cast
  rw [hset]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : Real.exp (Real.log (1 / δ)) = 1 / δ := Real.exp_log (by positivity)
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  rw [he, hlog]
  have : δ * (1 / δ - 1) - -Real.log δ * (δ + (1 - δ)) = (1 - δ) + Real.log δ := by
    field_simp; ring
  rw [this, Real.exp_add, Real.exp_log hδ]
  apply mul_le_mul_of_nonneg_right _ hδ.le
  exact Real.exp_le_exp.2 (by linarith)

variable {β : Type*} [MeasurableSpace β]

lemma cell (W : Ω → β) (hW : Measurable W)
    (hind : Indep (⨆ x : ℝ, MeasurableSpace.comap (fun ω => N.count x ω) inferInstance)
      (MeasurableSpace.comap W inferInstance) P)
    (Z : Ω → ℝ) (hZ : Measurable[MeasurableSpace.comap W inferInstance] Z)
    {j : ℕ} (hj : 1 ≤ j) (b : ℕ → ℝ) :
    P {ω | (∃ X, 0 ≤ X ∧ j ≤ N.count X ω) ∧ pt (fun x => N.count x ω) j =
      Z ω + ∑ i ∈ Finset.Icc 1 (j - 1), b i * pt (fun x => N.count x ω) i} = 0 := by
  haveI := N.prob
  set E := {ω | (∃ X, 0 ≤ X ∧ j ≤ N.count X ω) ∧ pt (fun x => N.count x ω) j =
      Z ω + ∑ i ∈ Finset.Icc 1 (j - 1), b i * pt (fun x => N.count x ω) i} with hE
  have hfull : ∀ x : ℝ, Measurable[⨆ x : ℝ, MeasurableSpace.comap (fun ω => N.count x ω)
      inferInstance] (fun ω => N.count x ω) := fun x =>
    Measurable.of_comap_le (le_iSup (fun x : ℝ =>
      MeasurableSpace.comap (fun ω => N.count x ω) inferInstance) x)
  have hEK : ∀ K : ℕ, P (E ∩ {ω | pt (fun x => N.count x ω) j ≤ K}) = 0 := by
    intro K
    have key : ∀ m : ℕ, 2 ≤ m → P (E ∩ {ω | pt (fun x => N.count x ω) j ≤ K}) ≤
        ENNReal.ofReal (Real.exp 1 * (1 + K) / m) := by
      intro m hm
      have hm0 : (0 : ℝ) < m := by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
                                   linarith
      set δ : ℝ := 1 / m with hδ
      have hδ0 : 0 < δ := by positivity
      have hδ1 : δ < 1 := by
        rw [hδ, div_lt_one hm0]; exact_mod_cast (show 1 < m by omega)
      set M := K * m with hM
      set A : ℕ → Set Ω := fun k => {ω | N.count (k * δ) ω = j - 1 ∧
        Z ω + ∑ i ∈ Finset.Icc 1 (j - 1), b i * crossT (fun x => N.count x ω) (k * δ) i ∈
          Ioc (k * δ) (k * δ + δ)} with hA
      set B : ℕ → Set Ω := fun k =>
        {ω | 1 ≤ N.count (k * δ + δ) ω - N.count (k * δ) ω} with hB
      set C : ℕ → Set Ω := fun k =>
        {ω | 2 ≤ N.count (k * δ + δ) ω - N.count (k * δ) ω} with hC
      -- on `A k`, the predicted location is computed from the true points
      have hAval : ∀ k ω, ω ∈ A k → Z ω + ∑ i ∈ Finset.Icc 1 (j - 1),
          b i * pt (fun x => N.count x ω) i ∈ Ioc (k * δ) (k * δ + δ) := by
        intro k ω hω
        have h2 := hω.2
        have hsum : ∑ i ∈ Finset.Icc 1 (j - 1), b i * crossT (fun x => N.count x ω) (k * δ) i =
            ∑ i ∈ Finset.Icc 1 (j - 1), b i * pt (fun x => N.count x ω) i := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hi' := Finset.mem_Icc.1 hi
          rw [crossT_eq_pt N ω (by positivity) hi'.1 (by rw [hω.1]; exact hi'.2)]
        rw [hsum] at h2; exact h2
      have hsub : E ∩ {ω | pt (fun x => N.count x ω) j ≤ K} ⊆
          (⋃ k ∈ Finset.range M, A k ∩ B k) ∪ ⋃ k ∈ Finset.range M, C k := by
        rintro ω ⟨⟨⟨X, hX, hjX⟩, hyeq⟩, hyK⟩
        simp only [mem_setOf_eq] at hyK
        obtain ⟨hy0, -, hjy, hbel⟩ := pt_spec (N.zero ω) (fun a b ha hab => N.mono ω ha hab)
          (cnt_right N ω) hj hX hjX
        set y := pt (fun x => N.count x ω) j with hy
        set kk := ⌈y / δ⌉₊ with hkk
        have hyδ : 0 < y / δ := div_pos hy0 hδ0
        have hkk1 : 1 ≤ kk := Nat.one_le_iff_ne_zero.2 (by
          intro h0; rw [hkk, Nat.ceil_eq_zero] at h0; linarith)
        have hkkM : kk ≤ M := by
          rw [hkk, Nat.ceil_le, hM]
          push_cast
          rw [div_le_iff₀ hδ0, hδ]
          field_simp
          exact hyK
        have hk_le : y / δ ≤ kk := Nat.le_ceil _
        have hk_lt : (kk : ℝ) < y / δ + 1 := Nat.ceil_lt_add_one hyδ.le
        have hcast : ((kk - 1 : ℕ) : ℝ) = (kk : ℝ) - 1 := by rw [Nat.cast_sub hkk1]; simp
        have hkδ0 : 0 ≤ ((kk - 1 : ℕ) : ℝ) * δ := by positivity
        have hkδy : ((kk - 1 : ℕ) : ℝ) * δ < y := by
          rw [hcast]
          have := (lt_div_iff₀ hδ0).1 (show (kk : ℝ) - 1 < y / δ by linarith)
          linarith
        have hyk1 : y ≤ ((kk - 1 : ℕ) : ℝ) * δ + δ := by
          rw [hcast]; have := (div_le_iff₀ hδ0).1 hk_le; linarith
        have hN1 := hbel _ ⟨hkδ0, hkδy⟩
        have hN2 := hjy.trans (N.mono ω hy0.le hyk1)
        have hkM : kk - 1 ∈ Finset.range M := Finset.mem_range.2 (by omega)
        by_cases hc : N.count (((kk - 1 : ℕ) : ℝ) * δ) ω = j - 1
        · left
          refine mem_iUnion₂.2 ⟨kk - 1, hkM, ⟨hc, ?_⟩, ?_⟩
          · have hsum : ∑ i ∈ Finset.Icc 1 (j - 1),
                b i * crossT (fun x => N.count x ω) (((kk - 1 : ℕ) : ℝ) * δ) i =
                ∑ i ∈ Finset.Icc 1 (j - 1), b i * pt (fun x => N.count x ω) i := by
              refine Finset.sum_congr rfl (fun i hi => ?_)
              have hi' := Finset.mem_Icc.1 hi
              rw [crossT_eq_pt N ω hkδ0 hi'.1 (by rw [hc]; exact hi'.2)]
            simp only [mem_Ioc]
            rw [hsum, ← hyeq]
            exact ⟨hkδy, hyk1⟩
          · show 1 ≤ _
            omega
        · right
          refine mem_iUnion₂.2 ⟨kk - 1, hkM, ?_⟩
          show 2 ≤ _
          omega
      -- independence of the cell increment from the past and from `W`
      have hprod : ∀ k : ℕ, P (A k ∩ B k) = P (A k) * P (B k) := by
        intro k
        have ha : 0 ≤ (k : ℝ) * δ := by positivity
        have hAB := past_indep N ha hδ0
        have hincr_le : MeasurableSpace.comap (fun ω => N.count ((k : ℝ) * δ + δ) ω -
            N.count ((k : ℝ) * δ) ω) inferInstance ≤
            ⨆ x : ℝ, MeasurableSpace.comap (fun ω => N.count x ω) inferInstance :=
          ((hfull _).sub (hfull _)).comap_le
        have hpast_le : past N ((k : ℝ) * δ) ≤
            ⨆ x : ℝ, MeasurableSpace.comap (fun ω => N.count x ω) inferInstance :=
          iSup₂_le (fun x _ => le_iSup (fun x : ℝ =>
            MeasurableSpace.comap (fun ω => N.count x ω) inferInstance) x)
        have hABC := indep_of_indep_of_le_left hind (sup_le hpast_le hincr_le)
        have hcomb := indep_comb (past_le N _) (meas_incr N _ _).comap_le hW.comap_le hAB hABC
        have hAm : MeasurableSet[past N ((k : ℝ) * δ) ⊔ MeasurableSpace.comap W inferInstance]
            (A k) := by
          have hNa : Measurable[past N ((k : ℝ) * δ)] (fun ω => N.count ((k : ℝ) * δ) ω) :=
            Measurable.of_comap_le (le_iSup₂ (f := fun x (_ : x ∈ Icc 0 ((k : ℝ) * δ)) =>
              MeasurableSpace.comap (fun ω => N.count x ω) inferInstance) _ ⟨ha, le_rfl⟩)
          have hcr : ∀ i, Measurable[past N ((k : ℝ) * δ)]
              (fun ω => crossT (fun x => N.count x ω) ((k : ℝ) * δ) i) := fun i =>
            crossT_meas (fun ω x => N.count x ω) ha (fun ω => stepN N ω _)
              (fun x hx => Measurable.of_comap_le (le_iSup₂ (f := fun x (_ : x ∈ Icc 0
                ((k : ℝ) * δ)) => MeasurableSpace.comap (fun ω => N.count x ω) inferInstance)
                x hx)) i
          have hV : Measurable[past N ((k : ℝ) * δ) ⊔ MeasurableSpace.comap W inferInstance]
              (fun ω => Z ω + ∑ i ∈ Finset.Icc 1 (j - 1),
                b i * crossT (fun x => N.count x ω) ((k : ℝ) * δ) i) := by
            refine (hZ.mono le_sup_right le_rfl).add ?_
            refine Finset.measurable_sum _ (fun i _ => ?_)
            exact measurable_const.mul ((hcr i).mono le_sup_left le_rfl)
          refine MeasurableSet.inter ?_ (hV measurableSet_Ioc)
          exact (hNa.mono le_sup_left le_rfl) (MeasurableSet.of_discrete (s := {j - 1}))
        have hBm : MeasurableSet[MeasurableSpace.comap (fun ω => N.count ((k : ℝ) * δ + δ) ω -
            N.count ((k : ℝ) * δ) ω) inferInstance] (B k) :=
          ⟨{x : ℕ | 1 ≤ x}, MeasurableSet.of_discrete, rfl⟩
        have := (Indep_iff _ _ _).1 hcomb (B k) (A k) hBm hAm
        rw [inter_comm, this, mul_comm]
      have hBbd : ∀ k : ℕ, P (B k) ≤ ENNReal.ofReal (Real.exp 1 * δ) := by
        intro k
        have := PU.incr_law_eq N (a := (k : ℝ) * δ) (by positivity) hδ0.le {x | 1 ≤ x}
        simp only [mem_setOf_eq] at this
        rw [show B k = {ω | 1 ≤ N.count ((k : ℝ) * δ + δ) ω - N.count ((k : ℝ) * δ) ω} from rfl,
          this]
        exact one_le_bd N hδ0 hδ1.le
      have hCbd : ∀ k : ℕ, P (C k) ≤ ENNReal.ofReal (Real.exp 1 * δ ^ 2) := by
        intro k
        have := PU.incr_law_eq N (a := (k : ℝ) * δ) (by positivity) hδ0.le {x | 2 ≤ x}
        simp only [mem_setOf_eq] at this
        rw [show C k = {ω | 2 ≤ N.count ((k : ℝ) * δ + δ) ω - N.count ((k : ℝ) * δ) ω} from rfl,
          this]
        exact PU.two_le N hδ0 hδ1
      have hAdisj : Set.PairwiseDisjoint (↑(Finset.range M)) A := by
        intro k _ k' _ hkk'
        rw [Function.onFun, Set.disjoint_left]
        intro ω h1 h2
        have v1 := hAval k ω h1
        have v2 := hAval k' ω h2
        rcases lt_or_gt_of_ne hkk' with hl | hl
        · have : ((k : ℝ) + 1) ≤ k' := by exact_mod_cast hl
          have : (k : ℝ) * δ + δ ≤ k' * δ := by nlinarith
          linarith [v1.2, v2.1]
        · have : ((k' : ℝ) + 1) ≤ k := by exact_mod_cast hl
          have : (k' : ℝ) * δ + δ ≤ k * δ := by nlinarith
          linarith [v2.2, v1.1]
      have hAmeas : ∀ k ∈ Finset.range M, MeasurableSet (A k) := by
        intro k _
        have ha : 0 ≤ (k : ℝ) * δ := by positivity
        have hNa : Measurable (fun ω => N.count ((k : ℝ) * δ) ω) := N.measurable _
        have hV : Measurable (fun ω => Z ω + ∑ i ∈ Finset.Icc 1 (j - 1),
            b i * crossT (fun x => N.count x ω) ((k : ℝ) * δ) i) := by
          refine (hZ.mono hW.comap_le le_rfl).add ?_
          refine Finset.measurable_sum _ (fun i _ => measurable_const.mul ?_)
          exact crossT_meas (fun ω x => N.count x ω) ha (fun ω => stepN N ω _)
            (fun x _ => N.measurable x) i
        exact (hNa (MeasurableSet.of_discrete (s := {j - 1}))).inter (hV measurableSet_Ioc)
      have hsumA : ∑ k ∈ Finset.range M, P (A k) ≤ 1 := by
        rw [← measure_biUnion_finset hAdisj hAmeas]
        exact prob_le_one
      calc P (E ∩ {ω | pt (fun x => N.count x ω) j ≤ K})
          ≤ P ((⋃ k ∈ Finset.range M, A k ∩ B k) ∪ ⋃ k ∈ Finset.range M, C k) :=
            measure_mono hsub
        _ ≤ ∑ k ∈ Finset.range M, P (A k ∩ B k) + ∑ k ∈ Finset.range M, P (C k) :=
            (measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _)
              (measure_biUnion_finset_le _ _))
        _ ≤ ∑ k ∈ Finset.range M, P (A k) * ENNReal.ofReal (Real.exp 1 * δ) +
              ∑ _k ∈ Finset.range M, ENNReal.ofReal (Real.exp 1 * δ ^ 2) := by
            refine add_le_add (Finset.sum_le_sum (fun k _ => ?_))
              (Finset.sum_le_sum (fun k _ => hCbd k))
            rw [hprod]; exact mul_le_mul_right (hBbd k) _
        _ ≤ 1 * ENNReal.ofReal (Real.exp 1 * δ) +
              M * ENNReal.ofReal (Real.exp 1 * δ ^ 2) := by
            rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            gcongr
        _ = ENNReal.ofReal (Real.exp 1 * (1 + K) / m) := by
            rw [one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            rw [hM, hδ]; push_cast; field_simp
    apply le_antisymm _ zero_le
    have ht : Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp 1 * (1 + K) / m)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
    exact ge_of_tendsto ht (eventually_atTop.2 ⟨2, key⟩)
  have hcov : E ⊆ ⋃ K : ℕ, (E ∩ {ω | pt (fun x => N.count x ω) j ≤ K}) :=
    fun ω hω => mem_iUnion.2 ⟨⌈pt (fun x => N.count x ω) j⌉₊, hω,
      show pt (fun x => N.count x ω) j ≤ _ from Nat.le_ceil _⟩
  exact measure_mono_null hcov (measure_iUnion_null hEK)

/-! ### Arrival epochs (copied from the event calculus) -/

section arrivals

open UnknownLoads.Refined

variable {D : LoadData}

lemma lam_int (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    IntervalIntegrable D.lam volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := D.C) (by simp)
    D.lam_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun r hr => ?_)
  have h0 := D.lam_nonneg r ⟨hs.trans hr.1, hr.2.trans ht⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact D.lam_le r ⟨hs.trans hr.1, hr.2.trans ht⟩

lemma cumRate_nonneg (D : LoadData) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ D.T) : 0 ≤ D.cumRate s := by
  unfold LoadData.cumRate
  exact intervalIntegral.integral_nonneg hs (fun x hx => D.lam_nonneg x ⟨hx.1, hx.2.trans hsT⟩)

lemma cumRate_sub (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s = ∫ x in s..t, D.lam x := by
  unfold LoadData.cumRate
  rw [← intervalIntegral.integral_add_adjacent_intervals (lam_int D le_rfl hs (hst.trans ht))
    (lam_int D hs hst ht)]
  ring

lemma cumRate_mono (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate s ≤ D.cumRate t := by
  have h := cumRate_sub D hs hst ht
  have : 0 ≤ ∫ x in s..t, D.lam x :=
    intervalIntegral.integral_nonneg hst (fun x hx => D.lam_nonneg x ⟨hs.trans hx.1, hx.2.trans ht⟩)
  linarith

lemma cumRate_lip (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s ≤ D.C * (t - s) := by
  rw [cumRate_sub D hs hst ht]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := D.C)
    (f := D.lam) (fun x hx => by
      rw [uIoc_of_le hst] at hx
      have h0 := D.lam_nonneg x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact D.lam_le x ⟨hs.trans hx.1.le, hx.2.trans ht⟩)
  rw [abs_of_nonneg (by linarith)] at this
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)

section prim

variable (prim : Primitives D Ω P) (n : ℕ) (ω : Ω)

lemma N_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    prim.arrivals n ω s ≤ prim.arrivals n ω t := by
  unfold Primitives.arrivals
  exact (prim.N 0).mono ω (mul_nonneg n.cast_nonneg (cumRate_nonneg D hs (hst.trans ht)))
    (mul_le_mul_of_nonneg_left (cumRate_mono D hs hst ht) n.cast_nonneg)

/-- Right-continuity of the arrival process: it is locally constant to the right. -/
lemma N_right {τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ D.T → prim.arrivals n ω r = prim.arrivals n ω τ := by
  set x0 := (n : ℝ) * D.cumRate τ with hx0
  have hx0nn : 0 ≤ x0 := mul_nonneg n.cast_nonneg (cumRate_nonneg D hτ hτT.le)
  have hrc := (prim.N 0).rightContinuous ω x0 hx0nn
  have hev : ∀ᶠ x in 𝓝[≥] x0, (prim.N 0).count x ω = (prim.N 0).count x0 ω := by
    have : Tendsto (fun s => (prim.N 0).count s ω) (𝓝[≥] x0)
        (𝓝 ((prim.N 0).count x0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hC0 : 0 ≤ D.C :=
    (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)
  have hden : 0 < (n : ℝ) * D.C + 1 := by positivity
  refine ⟨(u - x0) / ((n : ℝ) * D.C + 1), div_pos (sub_pos.mpr hu) hden, ?_⟩
  intro r hr hrT
  have h1 := cumRate_lip D hτ hr.1 hrT
  have h2 := cumRate_mono D hτ hr.1 hrT
  have h3 : r - τ < (u - x0) / ((n : ℝ) * D.C + 1) := by linarith [hr.2]
  rw [lt_div_iff₀ hden] at h3
  have hx : (n : ℝ) * D.cumRate r ∈ Ico x0 u := by
    constructor
    · exact mul_le_mul_of_nonneg_left h2 n.cast_nonneg
    · have : (n : ℝ) * (D.cumRate r - D.cumRate τ) ≤ (n : ℝ) * (D.C * (r - τ)) :=
        mul_le_mul_of_nonneg_left h1 n.cast_nonneg
      have h4 : (n : ℝ) * (D.C * (r - τ)) ≤ ((n : ℝ) * D.C + 1) * (r - τ) := by
        nlinarith [hr.1]
      linarith
  unfold Primitives.arrivals
  exact hsub hx

end prim


end arrivals

section main

open UnknownLoads.Refined

variable {D : LoadData}

lemma stepArr (prim : Primitives D Ω P) (n : ℕ) (ω : Ω) :
    StepFn (fun t => prim.arrivals n ω t) D.T :=
  ⟨by simp [Primitives.arrivals, LoadData.cumRate, (prim.N 0).zero],
    fun s t hs hst ht => N_mono prim n ω hs hst ht,
    fun τ hτ hτT => N_right prim n ω hτ hτT⟩

theorem points_generic (prim : Primitives D Ω P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ l : (ℕ × ℕ) →₀ ℚ, l ≠ 0 →
      (∀ p ∈ l.support, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ x : ℝ, 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω) →
      (∑ p ∈ l.support, (l p : ℝ) * sInf {x : ℝ | 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω}) ∉
        Submodule.span ℚ (Set.range fun k : ℕ =>
          D.mu * sInf {t : ℝ | t ∈ Icc 0 D.T ∧ k ≤ prim.arrivals n ω t}) := by
  haveI := (prim.N 0).prob
  rw [ae_all_iff]; intro n
  rw [ae_all_iff]; intro l
  by_cases hl : l = 0
  · exact ae_of_all _ (fun ω h => absurd hl h)
  by_cases hbad : ∃ p ∈ l.support, ¬ (1 ≤ p.1 ∧ 1 ≤ p.2)
  · obtain ⟨p, hp, hpn⟩ := hbad
    exact ae_of_all _ (fun ω _ hc => absurd ⟨(hc p hp).1, (hc p hp).2.1⟩ hpn)
  push Not at hbad
  obtain ⟨p0, hp0⟩ : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hl
  set cs := p0.1 with hcs
  set Sc := (l.support.filter (fun p => p.1 = cs)).image Prod.snd with hSc
  have hScne : Sc.Nonempty := ⟨p0.2, Finset.mem_image.2 ⟨p0, Finset.mem_filter.2 ⟨hp0, rfl⟩, rfl⟩⟩
  set js := Sc.max' hScne with hjs
  have hjs_mem : (cs, js) ∈ l.support := by
    obtain ⟨p, hp, hpj⟩ := Finset.mem_image.1 (Finset.max'_mem Sc hScne)
    have hp' := Finset.mem_filter.1 hp
    have : p = (cs, js) := Prod.ext hp'.2 hpj
    rw [← this]; exact hp'.1
  have hmax : ∀ p ∈ l.support, p.1 = cs → p.2 ≤ js := fun p hp hpc =>
    Finset.le_max' Sc _ (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpc⟩, rfl⟩)
  have hjs1 : 1 ≤ js := (hbad _ hjs_mem).2
  have hcs1 : 1 ≤ cs := (hbad p0 hp0).1
  have hL : (l (cs, js) : ℝ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.1 hjs_mem
  -- the arrival epochs and the points
  set ta : Ω → ℕ → ℝ := fun ω k => sInf {t : ℝ | t ∈ Icc 0 D.T ∧ k ≤ prim.arrivals n ω t}
    with hta
  set yy : Ω → ℕ × ℕ → ℝ := fun ω p => sInf {x : ℝ | 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω}
    with hyy
  suffices h : ∀ r : ℕ →₀ ℚ, ∀ᵐ ω ∂P, ¬ ((∀ p ∈ l.support, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      ∃ x : ℝ, 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω) ∧
      (∑ p ∈ l.support, (l p : ℝ) * yy ω p) = r.sum (fun k a => a • (D.mu * ta ω k))) by
    filter_upwards [ae_all_iff.2 h] with ω hω _ hconds hmem
    obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    exact hω r ⟨hconds, hr.symm⟩
  intro r
  -- the other drivers
  set W : Ω → ({c : ℕ // c ≠ cs} → ℝ → ℕ) := fun ω c t => (prim.N c.1).count t ω with hWdef
  have hW : Measurable W := by
    refine measurable_pi_lambda _ (fun c => measurable_pi_lambda _ (fun t => ?_))
    exact (prim.N c.1).measurable t
  have hWc : ∀ c : {c : ℕ // c ≠ cs}, ∀ t : ℝ,
      Measurable[MeasurableSpace.comap W inferInstance] (fun ω => (prim.N c.1).count t ω) :=
    fun c t => (measurable_pi_apply t).comp ((measurable_pi_apply c).comp (comap_measurable W))
  have hind : Indep (⨆ x : ℝ, MeasurableSpace.comap (fun ω => (prim.N cs).count x ω) inferInstance)
      (MeasurableSpace.comap W inferInstance) P := by
    have hI := prim.N_indep
    rw [iIndepFun_iff_iIndep] at hI
    have h2 := indep_iSup_of_disjoint (fun i => (measurable_pi_lambda _
      (fun t => (prim.N i).measurable t)).comap_le) hI
      (S := {cs}) (T := {c | c ≠ cs}) (by simp)
    refine indep_of_indep_of_le h2 ?_ ?_
    · refine iSup_le (fun x => ?_)
      refine le_iSup₂_of_le (f := fun i (_ : i ∈ ({cs} : Set ℕ)) => MeasurableSpace.comap
        (fun ω => fun t : ℝ => (prim.N i).count t ω) MeasurableSpace.pi) cs rfl ?_
      have hx : Measurable[MeasurableSpace.comap (fun ω => fun t : ℝ => (prim.N cs).count t ω)
          MeasurableSpace.pi] (fun ω => (prim.N cs).count x ω) :=
        (measurable_pi_apply x).comp (comap_measurable (fun ω => fun t : ℝ => (prim.N cs).count t ω))
      exact hx.comap_le
    · have hWm := @measurable_pi_lambda Ω {c : ℕ // c ≠ cs} (fun _ => ℝ → ℕ)
        (⨆ i ∈ {c | c ≠ cs}, MeasurableSpace.comap
          (fun ω => fun t : ℝ => (prim.N i).count t ω) MeasurableSpace.pi) _ W
        (fun c => Measurable.mono (comap_measurable _)
          (le_iSup₂ (f := fun i (_ : i ∈ {c | c ≠ cs}) => MeasurableSpace.comap
          (fun ω => fun t : ℝ => (prim.N i).count t ω) MeasurableSpace.pi) c.1 c.2) le_rfl)
      exact hWm.comap_le
  -- the predicted location
  set Z : Ω → ℝ := fun ω => (r.sum (fun k a => a • (D.mu * ta ω k)) -
      ∑ p ∈ l.support.filter (fun p => p.1 ≠ cs), (l p : ℝ) * yy ω p) / l (cs, js) with hZdef
  have hZ : Measurable[MeasurableSpace.comap W inferInstance] Z := by
    have h0 : (0 : ℕ) ≠ cs := by omega
    have hta_m : ∀ k, Measurable[MeasurableSpace.comap W inferInstance] (fun ω => ta ω k) := by
      intro k
      exact crossT_meas (fun ω t => prim.arrivals n ω t) D.T_pos.le (fun ω => stepArr prim n ω)
        (fun x _ => hWc ⟨0, h0⟩ _) k
    have hyy_m : ∀ p : ℕ × ℕ, p.1 ≠ cs →
        Measurable[MeasurableSpace.comap W inferInstance] (fun ω => yy ω p) := by
      intro p hp
      exact pt_meas (fun ω x => (prim.N p.1).count x ω) (fun ω => (prim.N p.1).zero ω)
        (fun ω a b ha hab => (prim.N p.1).mono ω ha hab) (fun ω a ha => cnt_right _ ω a ha)
        (fun x _ => hWc ⟨p.1, hp⟩ x) p.2
    refine Measurable.div_const (Measurable.sub ?_ ?_) _
    · simp only [Finsupp.sum]
      refine Finset.measurable_sum _ (fun k _ => ?_)
      simp only [Rat.smul_def]
      exact measurable_const.mul (measurable_const.mul (hta_m k))
    · refine Finset.measurable_sum _ (fun p hp => ?_)
      exact measurable_const.mul (hyy_m p (Finset.mem_filter.1 hp).2)
  have hcell := cell (prim.N cs) W hW hind Z hZ hjs1 (fun i => -(l (cs, i) : ℝ) / l (cs, js))
  refine measure_mono_null ?_ hcell
  intro ω hω
  obtain ⟨hconds, hsum⟩ := not_not.1 hω
  simp only [mem_setOf_eq]
  obtain ⟨-, -, hreach⟩ := hconds _ hjs_mem
  refine ⟨hreach, ?_⟩
  -- algebra
  have hsplit := Finset.sum_filter_add_sum_filter_not l.support (fun p => p.1 = cs)
    (fun p => (l p : ℝ) * yy ω p)
  have himg : ∑ p ∈ l.support.filter (fun p => p.1 = cs), (l p : ℝ) * yy ω p =
      ∑ i ∈ Finset.Icc 1 js, (l (cs, i) : ℝ) * yy ω (cs, i) := by
    rw [← Finset.sum_image (s := Finset.Icc 1 js) (g := fun i => (cs, i))
      (f := fun p => (l p : ℝ) * yy ω p) (fun a _ b _ h => (Prod.ext_iff.1 h).2)]
    apply Finset.sum_subset
    · intro p hp
      have hp' := Finset.mem_filter.1 hp
      refine Finset.mem_image.2 ⟨p.2, Finset.mem_Icc.2 ⟨(hbad p hp'.1).2,
        hmax p hp'.1 hp'.2⟩, ?_⟩
      exact Prod.ext hp'.2.symm rfl
    · intro p hp hnot
      have : l p = 0 := by
        by_contra h
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
        exact hnot (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, rfl⟩)
      simp [this]
  have htop := Finset.sum_Icc_succ_top (show 1 ≤ js - 1 + 1 by omega)
    (fun i => (l (cs, i) : ℝ) * yy ω (cs, i))
  rw [show js - 1 + 1 = js by omega] at htop
  rw [himg, htop] at hsplit
  rw [← hsplit] at hsum
  have hb : ∑ i ∈ Finset.Icc 1 (js - 1), -(l (cs, i) : ℝ) / l (cs, js) *
      pt (fun x => (prim.N cs).count x ω) i =
      -(∑ i ∈ Finset.Icc 1 (js - 1), (l (cs, i) : ℝ) * yy ω (cs, i)) / l (cs, js) := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hyy]; unfold pt; ring
  rw [hb]
  simp only [hZdef]
  have hy : pt (fun x => (prim.N cs).count x ω) js = yy ω (cs, js) := rfl
  rw [hy]
  field_simp
  linarith [hsum]

end main

end UnknownLoads.Refined.PG


open UnknownLoads.Refined UnknownLoads.Refined.PG in
theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (prim : Primitives D Ω P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ l : (ℕ × ℕ) →₀ ℚ, l ≠ 0 →
      (∀ p ∈ l.support, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ x : ℝ, 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω) →
      (∑ p ∈ l.support, (l p : ℝ) * sInf {x : ℝ | 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω}) ∉
        Submodule.span ℚ (Set.range fun k : ℕ =>
          D.mu * sInf {t : ℝ | t ∈ Icc 0 D.T ∧ k ≤ prim.arrivals n ω t}) :=
  points_generic prim
