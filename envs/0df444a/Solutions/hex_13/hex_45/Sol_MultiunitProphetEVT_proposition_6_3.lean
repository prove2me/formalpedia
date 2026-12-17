-- Prove2me | solution 1 for MultiunitProphetEVT.proposition_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:00:57.204611+00:00
-- url     : https://prove2.me/submissions/65f1117e-eddb-46dc-81e2-247eae9acb23

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq
import Theorems.hex_24.hex_df.Thm_MultiunitProphetEVT_lemma_6_2
import Theorems.hex_54.hex_64.Thm_MultiunitProphetEVT_exists_isVSeq
import Theorems.hex_1f.hex_23.Thm_MultiunitProphetEVT_frechet_dp_normalization
import Theorems.hex_4a.hex_d5.Thm_MultiunitProphetEVT_frechet_tail_integral
import Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar
import Theorems.hex_f0.hex_cc.Thm_MultiunitProphetEVT_frechet_mean_finite

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- Harmonic partial sums `H n = ∑_{i<n} 1/(i+1)`. -/
private lemma harm_succ (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 : ℝ) / ((i : ℝ) + 1)) =
      (∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) + 1 / ((n : ℝ) + 1) :=
  Finset.sum_range_succ _ _

/-- Drift lemma: if the increments tend to zero and, for every small `ε`, the sequence is pushed
up by at least `η/n` when it is below `g - ε` and pushed down by at least `η/n` when it is above
`g + ε`, then it converges to `g`. -/
private lemma drift_tendsto (x : ℕ → ℝ) (g ε0 : ℝ) (hε0 : 0 < ε0)
    (hinc : Tendsto (fun n : ℕ => x n - x (n - 1)) atTop (nhds 0))
    (hup : ∀ ε, 0 < ε → ε < ε0 → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      g + ε ≤ x (n - 1) → x n - x (n - 1) ≤ -(η / n))
    (hlo : ∀ ε, 0 < ε → ε < ε0 → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      x (n - 1) ≤ g - ε → η / n ≤ x n - x (n - 1)) :
    Tendsto x atTop (nhds g) := by
  have hH : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := min (ε / 3) (ε0 / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have heε : e ≤ ε / 3 := min_le_left _ _
  have heε0 : e < ε0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨η1, hη1, hU⟩ := hup e he0 heε0
  obtain ⟨η2, hη2, hL⟩ := hlo e he0 heε0
  have hI : ∀ᶠ n : ℕ in atTop, |x n - x (n - 1)| < e := by
    have := hinc.eventually (Metric.ball_mem_nhds 0 he0)
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU.and (hL.and (hI.and (eventually_ge_atTop 1))))
  have hHN : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1))
      atTop atTop := by
    refine (hH.comp (tendsto_add_atTop_nat N)).congr (fun m => ?_)
    simp only [Function.comp, add_comm]
  -- the sequence gets above `g - e` at some time `m ≥ N`
  have hreachL : ∃ m, N ≤ m ∧ g - e < x m := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ m : ℕ, x N + η2 * ((∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) ≤ x (N + m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨-, hl, -, hn1⟩ := hN (N + m + 1) (by omega)
        have hsub : N + m + 1 - 1 = N + m := by omega
        rw [hsub] at hl
        have := hl (hcon (N + m) (by omega))
        rw [show N + (m + 1) = N + m + 1 by ring, harm_succ]
        have hc : ((N + m + 1 : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hc] at this
        have : η2 * (1 / (((N + m : ℕ) : ℝ) + 1)) = η2 / (((N + m : ℕ) : ℝ) + 1) := by ring
        nlinarith
    obtain ⟨m, hm⟩ := hHN.eventually
      (eventually_gt_atTop ((∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) +
        (g - x N) / η2)) |>.exists
    have h1 := hgrow m
    have h2 := hcon (N + m) (by omega)
    have : (g - x N) / η2 * η2 = g - x N := div_mul_cancel₀ _ hη2.ne'
    nlinarith
  have hreachU : ∃ m, N ≤ m ∧ x m < g + e := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ m : ℕ, x (N + m) ≤ x N - η1 * ((∑ i ∈ Finset.range (N + m),
        (1 : ℝ) / ((i : ℝ) + 1)) - ∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        obtain ⟨hu, -, -, hn1⟩ := hN (N + m + 1) (by omega)
        have hsub : N + m + 1 - 1 = N + m := by omega
        rw [hsub] at hu
        have := hu (hcon (N + m) (by omega))
        rw [show N + (m + 1) = N + m + 1 by ring, harm_succ]
        have hc : ((N + m + 1 : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hc] at this
        have : η1 * (1 / (((N + m : ℕ) : ℝ) + 1)) = η1 / (((N + m : ℕ) : ℝ) + 1) := by ring
        nlinarith
    obtain ⟨m, hm⟩ := hHN.eventually
      (eventually_gt_atTop ((∑ i ∈ Finset.range N, (1 : ℝ) / ((i : ℝ) + 1)) +
        (x N - g) / η1)) |>.exists
    have h1 := hgrow m
    have h2 := hcon (N + m) (by omega)
    have : (x N - g) / η1 * η1 = x N - g := div_mul_cancel₀ _ hη1.ne'
    nlinarith
  obtain ⟨m1, hm1N, hm1⟩ := hreachL
  obtain ⟨m2, hm2N, hm2⟩ := hreachU
  have hstayL : ∀ n, m1 ≤ n → g - 2 * e < x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      obtain ⟨-, hl, hi, -⟩ := hN (n + 1) (by omega)
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub] at hl hi
      by_cases h : x n ≤ g - e
      · have := hl h
        have : 0 < η2 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      · push Not at h
        have := (abs_lt.mp hi).1
        linarith
  have hstayU : ∀ n, m2 ≤ n → x n < g + 2 * e := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      obtain ⟨hu, -, hi, -⟩ := hN (n + 1) (by omega)
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub] at hu hi
      by_cases h : g + e ≤ x n
      · have := hu h
        have : 0 < η1 / ((n + 1 : ℕ) : ℝ) := by positivity
        linarith
      · push Not at h
        have := (abs_lt.mp hi).2
        linarith
  refine ⟨max m1 m2, fun n hn => ?_⟩
  have h1 := hstayL n (le_trans (le_max_left _ _) hn)
  have h2 := hstayU n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma dp_facts (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) μ) :
    ∀ t j : ℕ, 0 ≤ dpVal μ t j ∧ dpVal μ t j ≤ dpVal μ t (j + 1) := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  have hI : ∀ τ : ℝ, ∫ x in Ici τ, x ∂μ ≤ ∫ x, x ∂μ := fun τ => setIntegral_le_integral hmean hae
  have hI0 : ∀ τ : ℝ, 0 ≤ ∫ x in Ici τ, x ∂μ :=
    fun τ => integral_nonneg_of_ae (ae_restrict_of_ae hae)
  intro t
  induction t with
  | zero => intro j; simp [dpVal]
  | succ t ih =>
    have hbdd : ∀ j, BddAbove (range fun τ : Ici (0 : ℝ) => (∫ x in Ici (τ : ℝ), x ∂μ) +
        dpVal μ t j * μ.real (Ici (τ : ℝ)) + dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ))) := by
      intro j
      refine ⟨(∫ x, x ∂μ) + dpVal μ t j + dpVal μ t (j + 1), ?_⟩
      rintro _ ⟨τ, rfl⟩
      have h1 := hI τ
      have h2 : μ.real (Ici (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h3 : μ.real (Iio (τ : ℝ)) ≤ 1 := measureReal_le_one
      have h4 := (ih j).1
      have h5 := (ih (j + 1)).1
      simp only
      nlinarith
    have hpos : ∀ j, 0 ≤ dpVal μ (t + 1) (j + 1) := by
      intro j
      simp only [dpVal]
      refine le_trans ?_ (le_ciSup (hbdd j) ⟨0, Set.mem_Ici.mpr le_rfl⟩)
      have := hI0 0
      have h4 := (ih j).1
      have h5 := (ih (j + 1)).1
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (0 : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (0 : ℝ))
      simp only
      positivity
    intro j
    cases j with
    | zero =>
      refine ⟨by simp [dpVal], ?_⟩
      have := hpos 0
      simpa [dpVal] using this
    | succ j =>
      refine ⟨hpos j, ?_⟩
      simp only [dpVal]
      refine ciSup_mono (hbdd (j + 1)) (fun τ => ?_)
      have h1 := (ih j).2
      have h2 := (ih (j + 1)).2
      have h6 := measureReal_nonneg (μ := μ) (s := Ici (τ : ℝ))
      have h7 := measureReal_nonneg (μ := μ) (s := Iio (τ : ℝ))
      nlinarith

private lemma dp_zero (μ : Measure ℝ) (n : ℕ) : dpVal μ n 0 = 0 := by
  cases n <;> simp [dpVal]

/-- A nonnegative sequence that never increases above `M` and gains at most `1` per step below
`M` is bounded. -/
private lemma bdd_of_cap (x : ℕ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (M : ℝ)
    (hstep : ∀ᶠ n : ℕ in atTop, (M ≤ x (n - 1) → x n ≤ x (n - 1)) ∧ (x (n - 1) < M → x n ≤ M + 1)) :
    ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep.and (eventually_ge_atTop 1))
  set B := max (x N) (M + 1)
  have hclaim : ∀ m : ℕ, x (N + m) ≤ B := by
    intro m
    induction m with
    | zero => exact le_max_left _ _
    | succ m ih =>
      obtain ⟨⟨h1, h2⟩, -⟩ := hN (N + (m + 1)) (by omega)
      have hsub : N + (m + 1) - 1 = N + m := by omega
      rw [hsub] at h1 h2
      by_cases h : M ≤ x (N + m)
      · exact le_trans (h1 h) ih
      · push Not at h
        exact le_trans (h2 h) (le_max_right _ _)
  refine ⟨B + ∑ i ∈ Finset.range N, x i, fun n => ?_⟩
  rw [abs_of_nonneg (hx0 n)]
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, x i := Finset.sum_nonneg (fun i _ => hx0 i)
  have hB0 : 0 ≤ B := le_trans (hx0 N) (le_max_left _ _)
  rcases lt_or_ge n N with h | h
  · have := Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_range.mpr h)
    linarith
  · have := hclaim (n - N)
    rw [Nat.add_sub_cancel' h] at this
    linarith

private noncomputable def gS (γ : ℝ) (v : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else v j / (1 - γ) ^ γ

private lemma g_facts (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (v : ℕ → ℝ) (hv : IsVSeq γ v)
    (j : ℕ) (hj : 1 ≤ j) :
    gS γ v (j - 1) < gS γ v j ∧
      γ * gS γ v j = γ / (1 - γ) * (gS γ v j - gS γ v (j - 1)) ^ (-((1 - γ) / γ)) := by
  set A := 1 - γ with hA
  have hA0 : 0 < A := by rw [hA]; linarith
  have hAg : A ^ (-γ) = (A ^ γ)⁻¹ := Real.rpow_neg hA0.le γ
  have hAexp : (A ^ (-γ)) ^ (-((1 - γ) / γ)) = A ^ (1 - γ) := by
    rw [← Real.rpow_mul hA0.le]; congr 1; field_simp
  have hA1 : A ^ (1 - γ) = A * A ^ (-γ) := by
    rw [show (1 : ℝ) - γ = 1 + -γ by ring, Real.rpow_add hA0, Real.rpow_one]
  have hAγ : 0 < A ^ γ := Real.rpow_pos_of_pos hA0 γ
  rcases Nat.lt_or_ge j 2 with h | h
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [gS, Nat.sub_self, if_true, one_ne_zero, if_false, hv.1, sub_zero]
    refine ⟨by positivity, ?_⟩
    rw [one_div, ← hAg, hAexp, hA1]
    field_simp
  · obtain ⟨hz, hiff⟩ := hv.2 j h
    set z := v j - v (j - 1) with hzdef
    have hroot := (hiff z hz).mpr rfl
    have hj0 : j ≠ 0 := by omega
    have hj10 : j - 1 ≠ 0 := by omega
    simp only [gS, hj0, hj10, if_false]
    refine ⟨by rw [div_lt_div_iff_of_pos_right hAγ]; linarith, ?_⟩
    have hsplit : z ^ (1 / γ) = z * z ^ (1 / γ - 1) := by
      rw [show (1 : ℝ) / γ = 1 + (1 / γ - 1) by ring, Real.rpow_add hz, Real.rpow_one]
      ring_nf
    have hβ : (1 : ℝ) / γ - 1 = (1 - γ) / γ := by field_simp
    have hvk : v j * z ^ ((1 - γ) / γ) = 1 := by
      rw [← hβ]
      have : v j = z + v (j - 1) := by rw [hzdef]; ring
      rw [this]; linarith
    have hzpow : z ^ (-((1 - γ) / γ)) = v j := by
      rw [Real.rpow_neg hz.le]
      have hp : 0 < z ^ ((1 - γ) / γ) := Real.rpow_pos_of_pos hz _
      field_simp; linarith
    have hdiff : v j / A ^ γ - v (j - 1) / A ^ γ = z * A ^ (-γ) := by
      rw [hAg, hzdef]; field_simp
    rw [hdiff, Real.mul_rpow hz.le (Real.rpow_nonneg hA0.le _), hzpow, hAexp, hA1, hAg, ← hA]
    field_simp

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ v : ℕ → ℝ, IsVSeq γ v ∧ ∀ k : ℕ, 1 ≤ k →
      (fun n : ℕ => dpVal μ n k - v k / (1 - γ) ^ γ * U μ n)
        =o[atTop] (fun n : ℕ => U μ n) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hmean := frechet_mean_finite μ hμ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨V, hVpos, hVU, hVs, hφlim⟩ := frechet_dp_normalization μ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨hint, -, -, -⟩ := frechet_tail_integral μ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨hUinf, -⟩ := frechet_quantile_regVar μ γ hγ0 hD
  obtain ⟨v, hv⟩ := exists_isVSeq γ ⟨hγ0, hγ1⟩
  set c0 := γ / (1 - γ) with hc0def
  set β := (1 - γ) / γ with hβdef
  have hc0 : 0 < c0 := div_pos hγ0 (by linarith)
  have hβ0 : 0 < β := div_pos (by linarith) hγ0
  have hUn : Tendsto (fun n : ℕ => U μ n) atTop atTop := hUinf.comp tendsto_natCast_atTop_atTop
  have hUpos : ∀ᶠ n : ℕ in atTop, 0 < U μ n := hUn.eventually (eventually_gt_atTop 0)
  have hVinf : Tendsto V atTop atTop := by
    refine (hVU.pos_mul_atTop one_pos hUn).congr' ?_
    filter_upwards [hUpos] with n hn
    field_simp
  have hFnn : ∀ t, 0 ≤ tailF μ t := fun t => by
    unfold tailF; linarith [cdf_le_one μ t]
  have hRnn : ∀ a : ℝ, 0 ≤ ∫ u in Ioi a, tailF μ u :=
    fun a => setIntegral_nonneg measurableSet_Ioi (fun t _ => hFnn t)
  have hRanti : ∀ a b : ℝ, a ≤ b → (∫ u in Ioi b, tailF μ u) ≤ ∫ u in Ioi a, tailF μ u :=
    fun a b hab => setIntegral_mono_set (hint a)
      (Eventually.of_forall (fun t => hFnn t)) (Ioi_subset_Ioi hab).eventuallyLE
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℝ → ℝ,
      φ = fun (n : ℕ) (y : ℝ) => (n : ℝ) * (∫ u in Ioi (V (n - 1) * y), tailF μ u) / V n := ⟨_, rfl⟩
  have hφ : ∀ y, 0 < y → Tendsto (fun n => φ n y) atTop (nhds (c0 * y ^ (-β))) := by
    intro y hy; rw [hφdef]; exact hφlim y hy
  have hφanti : ∀ n : ℕ, ∀ y1 y2 : ℝ, y1 ≤ y2 → φ n y2 ≤ φ n y1 := by
    intro n y1 y2 h
    rw [hφdef]
    have := hRanti _ _ (mul_le_mul_of_nonneg_left h (hVpos (n - 1)).le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
      (hVpos n).le
  have hφnn : ∀ n y, 0 ≤ φ n y := by
    intro n y; rw [hφdef]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hRnn _)) (hVpos n).le
  have hφsmall : ∀ n : ℕ, 1 ≤ n → ∀ y, 0 ≤ y → φ n y / n ≤ (∫ u in Ioi 0, tailF μ u) / V n := by
    intro n hn y hy
    rw [hφdef]
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
    have := hRanti _ _ (mul_nonneg (hVpos (n - 1)).le hy)
    simp only
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hn1.ne']
    exact div_le_div_of_nonneg_right this (hVpos n).le
  have hR0V : Tendsto (fun n : ℕ => (∫ u in Ioi 0, tailF μ u) / V n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hVinf
  have hdp := dp_facts μ hμ hmean
  have hmain : ∀ j : ℕ, Tendsto (fun n : ℕ => dpVal μ n j / V n) atTop (nhds (gS γ v j)) := by
    intro j
    induction j with
    | zero => simp [dp_zero, gS]
    | succ j ih =>
      have hgf := g_facts γ hγ0 hγ1 v hv (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hgf
      obtain ⟨hgg, hgeq⟩ := hgf
      set gJ := gS γ v (j + 1) with hgJ
      set gj := gS γ v j with hgj
      obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, x = fun n => dpVal μ n (j + 1) / V n := ⟨_, rfl⟩
      obtain ⟨x', hx'def⟩ : ∃ x' : ℕ → ℝ, x' = fun n => dpVal μ n j / V n := ⟨_, rfl⟩
      obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => (n : ℝ) * (1 - V (n - 1) / V n) :=
        ⟨_, rfl⟩
      have hs : Tendsto s atTop (nhds γ) := by rw [hsdef]; exact hVs
      have hx' : Tendsto x' atTop (nhds gj) := by rw [hx'def]; exact ih
      have hx'1 : Tendsto (fun n => x' (n - 1)) atTop (nhds gj) :=
        hx'.comp (tendsto_sub_atTop_nat 1)
      have hx0 : ∀ n, 0 ≤ x n := fun n => by
        rw [hxdef]; exact div_nonneg (hdp n (j + 1)).1 (hVpos n).le
      have hd0 : ∀ n, 0 ≤ x n - x' n := fun n => by
        rw [hxdef, hx'def]
        simp only
        rw [← sub_div]
        exact div_nonneg (by linarith [(hdp n j).2]) (hVpos n).le
      have hkey : ∀ n : ℕ, 2 ≤ n → x n - x (n - 1) =
          (-(s n) * x (n - 1) + φ n (x (n - 1) - x' (n - 1))) / n := by
        intro n hn
        have h62 := lemma_6_2 μ hμ hmean n (j + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at h62
        have hV1 := hVpos (n - 1)
        have hV0 := hVpos n
        have harg : dpVal μ (n - 1) (j + 1) - dpVal μ (n - 1) j =
            V (n - 1) * (x (n - 1) - x' (n - 1)) := by
          rw [hxdef, hx'def]; simp only; field_simp
        rw [harg] at h62
        set Rv := ∫ u in Ioi (V (n - 1) * (x (n - 1) - x' (n - 1))), tailF μ u with hRv
        have e1 : x n = (dpVal μ (n - 1) (j + 1) + Rv) / V n := by
          rw [hxdef]; simp only; rw [h62]
        have e2 : x (n - 1) * V (n - 1) = dpVal μ (n - 1) (j + 1) := by
          rw [hxdef]; simp only; field_simp
        have e3 : φ n (x (n - 1) - x' (n - 1)) = n * Rv / V n := by rw [hφdef]
        have e4 : s n = n * (1 - V (n - 1) / V n) := by rw [hsdef]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        rw [e1, e3, e4, ← e2]
        field_simp
        ring
      -- boundedness
      set B' := |gj| + 1 with hB'
      set M := B' + 1 + c0 / γ with hM
      have hMB : M - B' = 1 + c0 / γ := by rw [hM]; ring
      have hMB1 : 1 ≤ M - B' := by rw [hMB]; have := div_pos hc0 hγ0; linarith
      have hlimM : Tendsto (fun n => -(s n) * M + φ n (M - B')) atTop
          (nhds (-γ * M + c0 * (M - B') ^ (-β))) :=
        (hs.neg.mul tendsto_const_nhds).add (hφ _ (by linarith))
      have hneg : -γ * M + c0 * (M - B') ^ (-β) < 0 := by
        have h1 : (M - B') ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hMB1 (by linarith)
        have h2 : c0 * (M - B') ^ (-β) ≤ c0 := by nlinarith
        have h3 : γ * M = γ * (B' + 1) + c0 := by rw [hM]; field_simp
        have h4 : 0 < B' + 1 := by rw [hB']; have := abs_nonneg gj; linarith
        nlinarith
      have hgB : gj < B' := by rw [hB']; have := le_abs_self gj; linarith
      have hstep : ∀ᶠ n : ℕ in atTop, (M ≤ x (n - 1) → x n ≤ x (n - 1)) ∧
          (x (n - 1) < M → x n ≤ M + 1) := by
        filter_upwards [eventually_ge_atTop 2, hx'1.eventually (gt_mem_nhds hgB),
          hlimM.eventually (gt_mem_nhds hneg), hs.eventually (lt_mem_nhds hγ0),
          hR0V.eventually (gt_mem_nhds one_pos)] with n hn2 hx'n hM' hsn hR0n
        have hk := hkey n hn2
        have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hnpos : (0 : ℝ) < n := by linarith
        constructor
        · intro hMx
          have hdge : M - B' ≤ x (n - 1) - x' (n - 1) := by linarith
          have hφle := hφanti n _ _ hdge
          have hsx : s n * M ≤ s n * x (n - 1) := mul_le_mul_of_nonneg_left hMx hsn.le
          have hnum : -(s n) * x (n - 1) + φ n (x (n - 1) - x' (n - 1)) < 0 := by linarith
          have : x n - x (n - 1) < 0 := by rw [hk]; exact div_neg_of_neg_of_pos hnum hnpos
          linarith
        · intro hxM
          have hsx : 0 ≤ s n * x (n - 1) := mul_nonneg hsn.le (hx0 _)
          have hsm := hφsmall n (by omega) _ (hd0 (n - 1))
          have : x n - x (n - 1) ≤ 1 := by
            rw [hk, add_div]
            have : -(s n) * x (n - 1) / n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) hnpos.le
            linarith
          linarith
      obtain ⟨C, hC⟩ := bdd_of_cap x hx0 M hstep
      -- increments tend to zero
      have hinc : Tendsto (fun n : ℕ => x n - x (n - 1)) atTop (nhds 0) := by
        have hbd : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun n : ℕ => x (n - 1)) :=
          isBoundedUnder_of ⟨C, fun n => by
            simp only [Function.comp, Real.norm_eq_abs]; exact hC (n - 1)⟩
        have t0 : Tendsto (fun n : ℕ => -(s n / n)) atTop (nhds 0) := by
          have := (hs.div_atTop tendsto_natCast_atTop_atTop).neg
          rwa [neg_zero] at this
        have t1 : Tendsto (fun n : ℕ => -(s n / n) * x (n - 1)) atTop (nhds 0) :=
          t0.zero_mul_isBoundedUnder_le hbd
        have t2 : Tendsto (fun n : ℕ => φ n (x (n - 1) - x' (n - 1)) / n) atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR0V
            (Eventually.of_forall fun n => div_nonneg (hφnn _ _) (Nat.cast_nonneg _)) ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          exact hφsmall n hn _ (hd0 (n - 1))
        have := t1.add t2
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        rw [hkey n hn]
        ring
      have hε0 : 0 < gJ - gj := by linarith
      have hup : ∀ ε, 0 < ε → ε < gJ - gj → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
          gJ + ε ≤ x (n - 1) → x n - x (n - 1) ≤ -(η / n) := by
        intro ε hε hεlt
        set y2 := gJ - gj + ε / 2 with hy2
        have hy2pos : 0 < y2 := by rw [hy2]; linarith
        set ℓ := -γ * (gJ + ε) + c0 * y2 ^ (-β) with hℓ
        have hlt : y2 ^ (-β) < (gJ - gj) ^ (-β) :=
          Real.rpow_lt_rpow_of_neg hε0 (by rw [hy2]; linarith) (by linarith)
        have hℓneg : ℓ < 0 := by
          have := mul_lt_mul_of_pos_left hlt hc0
          rw [hℓ]; nlinarith
        refine ⟨-ℓ / 2, by linarith, ?_⟩
        have hlim : Tendsto (fun n => -(s n) * (gJ + ε) + φ n y2) atTop (nhds ℓ) :=
          (hs.neg.mul tendsto_const_nhds).add (hφ _ hy2pos)
        filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds (show ℓ < ℓ / 2 by linarith)),
          hx'1.eventually (gt_mem_nhds (show gj < gj + ε / 2 by linarith)),
          hs.eventually (lt_mem_nhds hγ0)] with n hn2 hl hx'n hsn
        intro hxge
        rw [hkey n hn2]
        have hdge : y2 ≤ x (n - 1) - x' (n - 1) := by rw [hy2]; linarith
        have hφle := hφanti n _ _ hdge
        have hsx : s n * (gJ + ε) ≤ s n * x (n - 1) := mul_le_mul_of_nonneg_left hxge hsn.le
        have hnum : -(s n) * x (n - 1) + φ n (x (n - 1) - x' (n - 1)) ≤ ℓ / 2 := by linarith
        have : -(-ℓ / 2 / (n : ℝ)) = (ℓ / 2) / n := by ring
        rw [this]
        exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      have hlo : ∀ ε, 0 < ε → ε < gJ - gj → ∃ η, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
          x (n - 1) ≤ gJ - ε → η / n ≤ x n - x (n - 1) := by
        intro ε hε hεlt
        set y1 := gJ - gj - ε / 2 with hy1
        have hy1pos : 0 < y1 := by rw [hy1]; linarith
        set ℓ := -γ * (gJ - ε) + c0 * y1 ^ (-β) with hℓ
        have hlt : (gJ - gj) ^ (-β) < y1 ^ (-β) :=
          Real.rpow_lt_rpow_of_neg hy1pos (by rw [hy1]; linarith) (by linarith)
        have hℓpos : 0 < ℓ := by
          have := mul_lt_mul_of_pos_left hlt hc0
          rw [hℓ]; nlinarith
        refine ⟨ℓ / 2, by linarith, ?_⟩
        have hlim : Tendsto (fun n => -(s n) * (gJ - ε) + φ n y1) atTop (nhds ℓ) :=
          (hs.neg.mul tendsto_const_nhds).add (hφ _ hy1pos)
        filter_upwards [eventually_ge_atTop 2, hlim.eventually (lt_mem_nhds (show ℓ / 2 < ℓ by linarith)),
          hx'1.eventually (lt_mem_nhds (show gj - ε / 2 < gj by linarith)),
          hs.eventually (lt_mem_nhds hγ0)] with n hn2 hl hx'n hsn
        intro hxle
        rw [hkey n hn2]
        have hdle : x (n - 1) - x' (n - 1) ≤ y1 := by rw [hy1]; linarith
        have hφge := hφanti n _ _ hdle
        have hsx : s n * x (n - 1) ≤ s n * (gJ - ε) := mul_le_mul_of_nonneg_left hxle hsn.le
        have hnum : ℓ / 2 ≤ -(s n) * x (n - 1) + φ n (x (n - 1) - x' (n - 1)) := by linarith
        exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      have := drift_tendsto x gJ (gJ - gj) hε0 hinc hup hlo
      rw [hxdef] at this
      exact this
  refine ⟨v, hv, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have h1 : Tendsto (fun n : ℕ => dpVal μ n k / U μ n) atTop (nhds (v k / (1 - γ) ^ γ)) := by
    have := (hmain k).mul hVU
    rw [mul_one] at this
    simp only [gS, hk0, if_false] at this
    refine this.congr' ?_
    filter_upwards [hUpos] with n hn
    have := hVpos n
    field_simp
  rw [isLittleO_iff_tendsto']
  · have := h1.sub (tendsto_const_nhds (x := v k / (1 - γ) ^ γ))
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hUpos] with n hn
    field_simp
  · filter_upwards [hUpos] with n hn h0
    exact absurd h0 hn.ne'
