-- Prove2me | solution 1 for BOLDSelect.Balance.bold_sampling_gaps_of_consistent_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:48:44.855422+00:00
-- url     : https://prove2.me/submissions/30b2ce6e-796f-49ad-851d-fd00a2556a8d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_27.hex_ea.Thm_BOLDSelect_Balance_bold_same_order_of_consistent
import Theorems.hex_ac.hex_94.Thm_BOLDSelect_Balance_argmaxSet_eventually_singleton
import Theorems.hex_a7.hex_b4.Thm_BOLDSelect_Balance_bold_total_balance_of_consistent_strict
import Theorems.hex_f7.hex_0a.Thm_BOLDSelect_Balance_balanceTerm_representation

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


private lemma lam_step (A B A' B' : ℕ) (hA : A ≤ A') (hA' : A' ≤ A + 1) (hB : B ≤ B') (hB' : B' ≤ B + 1)
    (hsum : A' + B' ≤ A + B + 1) (hpos : 0 < A + B) :
    |(B' : ℝ) / (A' + B') - B / (A + B)| ≤ 1 / (A + B) := by
  have hS : (0 : ℝ) < A + B := by exact_mod_cast hpos
  have hS' : (0 : ℝ) < A' + B' := by
    have : (A : ℝ) + B ≤ A' + B' := by
      have : A + B ≤ A' + B' := by omega
      exact_mod_cast this
    linarith
  have rA : (A : ℝ) ≤ A' := by exact_mod_cast hA
  have rA' : (A' : ℝ) ≤ A + 1 := by exact_mod_cast hA'
  have rB : (B : ℝ) ≤ B' := by exact_mod_cast hB
  have rB' : (B' : ℝ) ≤ B + 1 := by exact_mod_cast hB'
  have rsum : (A' : ℝ) + B' ≤ A + B + 1 := by exact_mod_cast hsum
  have a0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have key : |(B' : ℝ) * (A + B) - (A' + B') * B| ≤ A' + B' := by
    rw [abs_le]; constructor
    · nlinarith [mul_le_mul_of_nonneg_right rA' b0, mul_le_mul_of_nonneg_right rB a0]
    · nlinarith [mul_le_mul_of_nonneg_right rB' a0, mul_le_mul_of_nonneg_right rA b0]
  rw [div_sub_div _ _ hS'.ne' hS.ne', abs_div, abs_of_pos (mul_pos hS' hS),
    div_le_div_iff₀ (mul_pos hS' hS) hS]
  nlinarith

private lemma sampleCount_succ' {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma sampleCount_const_of {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) (t s : ℕ) (hts : t ≤ s)
    (h : ∀ m, t ≤ m → m < s → xs m ≠ z) : sampleCount xs s z = sampleCount xs t z := by
  induction s, hts using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    rw [sampleCount_succ', if_neg (h s hs (Nat.lt_succ_self s)), add_zero]
    exact ih (fun m h1 h2 => h m h1 (h2.trans (Nat.lt_succ_self s)))

private lemma sampleCount_mono'' {M : ℕ} (xs : ℕ → Fin M) (z : Fin M) {t n : ℕ} (h : t ≤ n) :
    sampleCount xs t z ≤ sampleCount xs n z := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))



/-- consequences of continuity and strict monotonicity in the first coordinate on a box -/
private lemma box_facts (F : ℝ × ℝ × ℝ → ℝ) (l0 l1 a1 b1 a2 b2 : ℝ)
    (hF : ContinuousOn F (Icc l0 l1 ×ˢ (Icc a1 b1 ×ˢ Icc a2 b2)))
    (hmono : ∀ p ∈ Icc l0 l1 ×ˢ (Icc a1 b1 ×ˢ Icc a2 b2), ∀ l' ∈ Icc l0 l1, p.1 < l' →
      F p < F (l', p.2.1, p.2.2)) :
    (∀ ε > 0, ∃ η > 0, ∀ l s t l' s' t' : ℝ, l ∈ Icc l0 l1 → s ∈ Icc a1 b1 → t ∈ Icc a2 b2 →
      l' ∈ Icc l0 l1 → s' ∈ Icc a1 b1 → t' ∈ Icc a2 b2 → |l - l'| < η → |s - s'| < η →
      |t - t'| < η → |F (l, s, t) - F (l', s', t')| < ε) ∧
    (∀ δ > 0, ∃ η > 0, ∀ l s t l' : ℝ, l ∈ Icc l0 l1 → s ∈ Icc a1 b1 → t ∈ Icc a2 b2 →
      l' ∈ Icc l0 l1 → l + δ ≤ l' → F (l, s, t) + η ≤ F (l', s, t)) ∧
    (∀ l s t l' : ℝ, l ∈ Icc l0 l1 → s ∈ Icc a1 b1 → t ∈ Icc a2 b2 →
      l' ∈ Icc l0 l1 → l ≤ l' → F (l, s, t) ≤ F (l', s, t)) := by
  set K := Icc l0 l1 ×ˢ (Icc a1 b1 ×ˢ Icc a2 b2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hF) ε hε
    refine ⟨η, hη, fun l s t l' s' t' hl hs ht hl' hs' ht' h1 h2 h3 => ?_⟩
    have hd : dist (l, s, t) (l', s', t') < η := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt h1 (max_lt h2 h3)
    have := hU (l, s, t) ⟨hl, hs, ht⟩ (l', s', t') ⟨hl', hs', ht'⟩ hd
    rwa [Real.dist_eq] at this
  · intro δ hδ
    set K2 : Set (ℝ × (ℝ × ℝ × ℝ)) := (Icc l0 l1 ×ˢ K) ∩ {q | q.2.1 + δ ≤ q.1}
    have hK2 : IsCompact K2 := (isCompact_Icc.prod hK).inter_right
      (isClosed_le (by fun_prop) (by fun_prop))
    set G : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun q => F (q.1, q.2.2.1, q.2.2.2) - F q.2
    have hGc : ContinuousOn G K2 := by
      have c1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ × ℝ) => F (q.1, q.2.2.1, q.2.2.2)) K2 :=
        hF.comp (by fun_prop) (fun q hq => ⟨hq.1.1, hq.1.2.2.1, hq.1.2.2.2⟩)
      have c2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ × ℝ) => F q.2) K2 :=
        hF.comp (by fun_prop) (fun q hq => hq.1.2)
      exact c1.sub c2
    have hGpos : ∀ q ∈ K2, 0 < G q := by
      intro q hq
      have := hmono q.2 hq.1.2 q.1 hq.1.1 (by linarith [hq.2.out])
      simp only [G]; linarith
    obtain ⟨η, hη, hgap⟩ : ∃ η > 0, ∀ q ∈ K2, η ≤ G q := by
      rcases K2.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun q hq => by rw [he] at hq; exact absurd hq (Set.notMem_empty _)⟩
      · obtain ⟨q0, hq0, hmin⟩ := hK2.exists_isMinOn hne hGc
        exact ⟨G q0, hGpos q0 hq0, fun q hq => hmin hq⟩
    refine ⟨η, hη, fun l s t l' hl hs ht hl' hll => ?_⟩
    have := hgap (l', (l, s, t)) ⟨⟨hl', hl, hs, ht⟩, hll⟩
    simp only [G] at this
    linarith
  · intro l s t l' hl hs ht hl' hll
    rcases hll.lt_or_eq with h | h
    · exact (hmono (l, s, t) ⟨hl, hs, ht⟩ l' hl' h).le
    · rw [h]

private lemma exists_sample_ge {M : ℕ} (xs : ℕ → Fin M) (z : Fin M)
    (h : Tendsto (fun n => sampleCount xs n z) atTop atTop) (n0 : ℕ) : ∃ m, n0 ≤ m ∧ xs m = z := by
  by_contra hc
  push Not at hc
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (h.eventually_gt_atTop (sampleCount xs n0 z))
  have h1 := sampleCount_const_of xs z n0 (max n0 n1) (le_max_left _ _) (fun m h1 _ => hc m h1)
  have h2 := hn1 (max n0 n1) (le_max_right _ _)
  omega

/-- share gain when the competitor `x*` grows by at most a factor `1 + ρ` -/
private lemma share_gain (A A' B B' n S Mr ε ρ : ℝ) (hn : 0 < n) (hS : 0 < S) (hM : 0 < Mr) (hε : 0 < ε)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ε / (4 * Mr)) (hρ1 : ρ ≤ 1)
    (hA : n ≤ S * A) (hAA' : A ≤ A') (hAA : A' ≤ (1 + ρ) * A) (hd : ε * n / (2 * Mr) ≤ B' - B)
    (hB : 0 ≤ B) (hBn : B ≤ n) (h1 : A + B ≤ n) (h2 : A' + B' ≤ n) :
    B / (A + B) + ε / (8 * Mr * S) ≤ B' / (A' + B') := by
  have hA0 : 0 < A := by
    by_contra h; push Not at h; nlinarith
  have hd0 : 0 ≤ B' - B := le_trans (by positivity) hd
  have hAB : 0 < A + B := by linarith
  have hAB' : 0 < A' + B' := by linarith
  have hC : 0 < (1 + ρ) * A + B' := by nlinarith
  have e1 : B' / ((1 + ρ) * A + B') ≤ B' / (A' + B') :=
    div_le_div_of_nonneg_left (by linarith) hAB' (by linarith)
  have key : B' / ((1 + ρ) * A + B') - B / (A + B) =
      A * ((B' - B) - ρ * B) / (((1 + ρ) * A + B') * (A + B)) := by
    field_simp; ring
  have hnum1 : ε * n / (4 * Mr) ≤ (B' - B) - ρ * B := by
    have : ρ * B ≤ ε / (4 * Mr) * n := mul_le_mul hρ hBn hB (by positivity)
    have h4 : ε * n / (4 * Mr) = ε * n / (2 * Mr) - ε / (4 * Mr) * n := by field_simp; ring
    linarith
  have hden : ((1 + ρ) * A + B') * (A + B) ≤ (2 * n) * n := by
    have h3 : (1 + ρ) * A + B' ≤ 2 * n := by
      have : ρ * A ≤ A := by nlinarith
      nlinarith
    exact mul_le_mul h3 h1 hAB.le (by positivity)
  have hnum : (n / S) * (ε * n / (4 * Mr)) ≤ A * ((B' - B) - ρ * B) :=
    mul_le_mul (by rw [div_le_iff₀ hS]; linarith) hnum1 (by positivity) hA0.le
  have : ε / (8 * Mr * S) ≤ A * ((B' - B) - ρ * B) / (((1 + ρ) * A + B') * (A + B)) := by
    rw [le_div_iff₀ (by positivity)]
    calc ε / (8 * Mr * S) * (((1 + ρ) * A + B') * (A + B)) ≤ ε / (8 * Mr * S) * ((2 * n) * n) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (n / S) * (ε * n / (4 * Mr)) := by field_simp; ring
      _ ≤ _ := hnum
  linarith

/-- share drop of a frozen alternative when the competitor grows by a factor `> 1 + ρ` -/
private lemma share_drop (A A' C n S1 S2 ρ : ℝ) (hn : 0 < n) (hS1 : 0 < S1) (hS2 : 0 < S2) (hρ0 : 0 < ρ)
    (hA : n ≤ S1 * A) (hCn : n ≤ S2 * C) (hρC : 2 ≤ ρ * C) (hAA : (1 + ρ) * A ≤ A')
    (h1 : A + C ≤ n) (h2 : (1 + ρ) * A + (C + 1) ≤ 2 * n) :
    (C + 1) / (A' + (C + 1)) + ρ / (4 * S1 * S2) ≤ C / (A + C) := by
  have hA0 : 0 < A := by
    by_contra h; push Not at h; nlinarith
  have hC0 : 0 < C := by
    by_contra h; push Not at h; nlinarith
  have hAC : 0 < A + C := by linarith
  have hD : 0 < (1 + ρ) * A + (C + 1) := by nlinarith
  have e1 : (C + 1) / (A' + (C + 1)) ≤ (C + 1) / ((1 + ρ) * A + (C + 1)) :=
    div_le_div_of_nonneg_left (by linarith) hD (by linarith)
  have key : C / (A + C) - (C + 1) / ((1 + ρ) * A + (C + 1)) =
      A * (ρ * C - 1) / ((A + C) * ((1 + ρ) * A + (C + 1))) := by
    field_simp; ring
  have hden : (A + C) * ((1 + ρ) * A + (C + 1)) ≤ n * (2 * n) :=
    mul_le_mul h1 h2 hD.le hn.le
  have hnum : (n / S1) * (ρ * (n / S2) / 2) ≤ A * (ρ * C - 1) := by
    apply mul_le_mul (by rw [div_le_iff₀ hS1]; linarith) _ (by positivity) hA0.le
    have : n / S2 ≤ C := by rw [div_le_iff₀ hS2]; linarith
    have : ρ * (n / S2) ≤ ρ * C := mul_le_mul_of_nonneg_left this hρ0.le
    linarith
  have : ρ / (4 * S1 * S2) ≤ A * (ρ * C - 1) / ((A + C) * ((1 + ρ) * A + (C + 1))) := by
    rw [le_div_iff₀ (by positivity)]
    calc ρ / (4 * S1 * S2) * ((A + C) * ((1 + ρ) * A + (C + 1))) ≤ ρ / (4 * S1 * S2) * (n * (2 * n)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = (n / S1) * (ρ * (n / S2) / 2) := by field_simp; ring
      _ ≤ _ := hnum
  linarith



private lemma sampleCount_pair_le' {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (a b : Fin M) (hab : a ≠ b) :
    sampleCount xs t a + sampleCount xs t b ≤ t := by
  have h := sampleCount_sum xs t
  have : ∑ x ∈ ({a, b} : Finset (Fin M)), sampleCount xs t x ≤ ∑ x, sampleCount xs t x :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hab] at this
  omega

private lemma share_anti (A A' B : ℝ) (hA : 0 ≤ A) (hAA : A ≤ A') (hB : 0 ≤ B) :
    B / (A' + B) ≤ B / (A + B) := by
  rcases hB.lt_or_eq with h | h
  · exact div_le_div_of_nonneg_left hB (by linarith) (by linarith)
  · rw [← h]; simp

set_option maxHeartbeats 1000000 in
theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t = z := by
  classical
  intro z hz ε0 hε0
  set ε := min ε0 (1 / 2) with hεdef
  have hε : 0 < ε := lt_min hε0 (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεε : ε ≤ ε0 := min_le_left _ _
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hμH : ∀ x, μ x ∈ Ioo (a x) (b x) := fun x => (hH x).2
  have hlim : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)) := fun x =>
    sampleMean_tendsto θ0 w xs x (μ x) (hLLN x) (hcons x)
  have hord := bold_same_order_of_consistent hM Fam hFam μ hμ a b hH Θ hΘ hA1 hA2 hA3 w hwΘ hLLN
    θ0 hθ0 xs hxs hcons
  have harg := argmaxSet_eventually_singleton θ μ hlim xstar hxstar
  have hΔ := bold_total_balance_of_consistent_strict hM Fam hFam μ hμ xstar hxstar a b hH Θ hΘ
    hA1 hA2 hA3 hS w hwΘ hLLN θ0 hθ0 xs hxs hcons
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  haveI : Nonempty (Fin M) := ⟨xstar⟩
  -- sample sizes of the same order
  have hK : ∀ x x', ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n x' := by
    intro x x'
    obtain ⟨B, hB1, hB2⟩ := exists_between (hord x x')
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hcons x').eventually_gt_atTop 0] with n hn hp
    have h0 : (N n x' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose K hK0 hKe using hK
  set B := 1 + ∑ y, (K y xstar + K xstar y) with hBdef
  have hKB : ∀ y, K y xstar ≤ B ∧ K xstar y ≤ B := by
    intro y
    have hs : K y xstar + K xstar y ≤ ∑ y, (K y xstar + K xstar y) :=
      Finset.single_le_sum (f := fun y => K y xstar + K xstar y)
        (fun z _ => add_nonneg (hK0 z xstar) (hK0 xstar z)) (Finset.mem_univ y)
    constructor <;> linarith [hK0 y xstar, hK0 xstar y]
  have hB1 : 1 ≤ B := by
    have := Finset.sum_nonneg (fun z (_ : z ∈ Finset.univ) => add_nonneg (hK0 z xstar) (hK0 xstar z))
    linarith
  set l0 := 1 / (1 + B)
  set l1 := B / (1 + B)
  have hl0 : 0 < l0 := by positivity
  have hl1 : l1 < 1 := by rw [div_lt_one (by positivity)]; linarith
  set lam : ℕ → Fin M → ℝ := fun t y => (N t y : ℝ) / (N t xstar + N t y) with hlamdef
  have hlamI : ∀ᶠ n in atTop, ∀ y, lam n y ∈ Icc l0 l1 := by
    rw [eventually_all]; intro y
    filter_upwards [hKe y xstar, hKe xstar y, (hcons xstar).eventually_gt_atTop 0] with n h1 h2 h3
    have hA : (0 : ℝ) < N n xstar := by exact_mod_cast h3
    have hB0 : (0 : ℝ) ≤ N n y := Nat.cast_nonneg _
    have e1 : (N n y : ℝ) ≤ B * N n xstar :=
      h1.trans (mul_le_mul_of_nonneg_right (hKB y).1 hA.le)
    have e2 : (N n xstar : ℝ) ≤ B * N n y :=
      h2.trans (mul_le_mul_of_nonneg_right (hKB y).2 hB0)
    have hS' : (0 : ℝ) < N n xstar + N n y := by linarith
    constructor
    · show 1 / (1 + B) ≤ (N n y : ℝ) / (N n xstar + N n y)
      rw [div_le_div_iff₀ (by positivity) hS']; nlinarith
    · show (N n y : ℝ) / (N n xstar + N n y) ≤ B / (1 + B)
      rw [div_le_div_iff₀ hS' (by positivity)]; nlinarith
  -- linear growth of every count
  have hcount : ∀ v, ∃ S : ℝ, 0 < S ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ S * N n v := by
    intro v
    refine ⟨(∑ x, K x v) + 1, by
      have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) => hK0 x v); positivity, ?_⟩
    filter_upwards [eventually_all.2 fun x => hKe x v] with n hn
    have hs := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs n)
    push_cast at hs
    have h1 : (n : ℝ) ≤ ∑ x, K x v * N n v := by
      rw [← hs]; exact Finset.sum_le_sum fun x _ => hn x
    rw [← Finset.sum_mul] at h1
    have : (0 : ℝ) ≤ N n v := Nat.cast_nonneg _
    nlinarith
  choose S hS0 hSe using hcount
  -- representation of the balance terms and of `Γ`
  have hRep : ∀ y, ∃ r > 0, ∃ T G : ℝ × ℝ × ℝ → ℝ, y ≠ xstar →
      ContinuousOn T (Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ y - r) (μ y + r))) ∧
      ContinuousOn G (Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ y - r) (μ y + r))) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ y - r) (μ y + r)),
        ∀ l' ∈ Icc l0 l1, p.1 < l' → T p < T (l', p.2.1, p.2.2) ∧ G p < G (l', p.2.1, p.2.2)) ∧
      (∀ p ∈ Icc l0 l1 ×ˢ (Icc (μ xstar - r) (μ xstar + r) ×ˢ Icc (μ y - r) (μ y + r)),
        0 ≤ T p ∧ 0 ≤ G p) ∧
      ∀ (N : Fin M → ℕ) (θ : Fin M → ℝ), θ xstar ∈ Icc (μ xstar - r) (μ xstar + r) →
        θ y ∈ Icc (μ y - r) (μ y + r) → (N y : ℝ) / (N xstar + N y) ∈ Icc l0 l1 →
        rateE Fam xstar (root Fam N θ xstar y) (θ xstar) / rateE Fam y (root Fam N θ xstar y) (θ y) =
          ENNReal.ofReal (T ((N y : ℝ) / (N xstar + N y), θ xstar, θ y)) ∧
        gammaRate Fam N θ xstar y =
          ENNReal.ofReal ((N xstar : ℝ) * G ((N y : ℝ) / (N xstar + N y), θ xstar, θ y)) := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨1, one_pos, fun _ => 0, fun _ => 0, fun h => absurd hy h⟩
    obtain ⟨r, hr, T, G, h⟩ := balanceTerm_representation Fam hFam μ Θ a b hΘ hA2 hS xstar y
      (hxstar y hy) (hμH xstar) (hμH y) l0 l1 hl0 hl1
    exact ⟨r, hr, T, G, fun _ => h⟩
  choose r hr T G hP using hRep
  have hTf : ∀ y, y ≠ xstar → _ := fun y hy => box_facts (T y) l0 l1 _ _ _ _ (hP y hy).1
    (fun p hp l' hl' h => ((hP y hy).2.2.1 p hp l' hl' h).1)
  have hGf : ∀ y, y ≠ xstar → _ := fun y hy => box_facts (G y) l0 l1 _ _ _ _ (hP y hy).2.1
    (fun p hp l' hl' h => ((hP y hy).2.2.1 p hp l' hl' h).2)
  -- constants
  set ρ := ε / (4 * M)
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  set δ3 := ρ / (4 * S xstar * S z)
  have hδ3 : 0 < δ3 := by have := hS0 xstar; have := hS0 z; positivity
  obtain ⟨ηT, hηT, hTgap⟩ := (hTf z hz).2.1 δ3 hδ3
  set ε2 := ηT / (8 * M)
  have hε2 : 0 < ε2 := by positivity
  have hδ2 : ∀ y, ∃ d > 0, y ≠ xstar → ∀ l s t l' s' t' : ℝ, l ∈ Icc l0 l1 →
      s ∈ Icc (μ xstar - r y) (μ xstar + r y) → t ∈ Icc (μ y - r y) (μ y + r y) →
      l' ∈ Icc l0 l1 → s' ∈ Icc (μ xstar - r y) (μ xstar + r y) → t' ∈ Icc (μ y - r y) (μ y + r y) →
      |l - l'| < d → |s - s'| < d → |t - t'| < d → |T y (l, s, t) - T y (l', s', t')| < ε2 := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨1, one_pos, fun h => absurd hy h⟩
    obtain ⟨d, hd, h⟩ := (hTf y hy).1 ε2 hε2
    exact ⟨d, hd, fun _ => h⟩
  choose d2 hd2 hT2 using hδ2
  obtain ⟨y2, hy2⟩ := Finite.exists_min d2
  set δ2m := d2 y2
  have hδ2m : 0 < δ2m := hd2 y2
  set δB := ε / (8 * M * (2 * S xstar))
  have hδB : 0 < δB := by have := hS0 xstar; positivity
  set δ1 := min δB δ2m
  have hδ1 : 0 < δ1 := lt_min hδB hδ2m
  have hηG : ∀ y, ∃ η > 0, y ≠ xstar → ∀ l s t l' : ℝ, l ∈ Icc l0 l1 →
      s ∈ Icc (μ xstar - r y) (μ xstar + r y) → t ∈ Icc (μ y - r y) (μ y + r y) →
      l' ∈ Icc l0 l1 → l + δ1 / 2 ≤ l' → G y (l, s, t) + η ≤ G y (l', s, t) := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨1, one_pos, fun h => absurd hy h⟩
    obtain ⟨η, hη, h⟩ := (hGf y hy).2.1 (δ1 / 2) (by positivity)
    exact ⟨η, hη, fun _ => h⟩
  choose ηG hηG0 hGgap using hηG
  obtain ⟨yG, hyG⟩ := Finite.exists_min ηG
  set ηGm := ηG yG
  have hηGm : 0 < ηGm := hηG0 yG
  set ε1 := ηGm / 8
  have hε1 : 0 < ε1 := by positivity
  have hκG : ∀ y, ∃ d > 0, y ≠ xstar → ∀ l s t l' s' t' : ℝ, l ∈ Icc l0 l1 →
      s ∈ Icc (μ xstar - r y) (μ xstar + r y) → t ∈ Icc (μ y - r y) (μ y + r y) →
      l' ∈ Icc l0 l1 → s' ∈ Icc (μ xstar - r y) (μ xstar + r y) → t' ∈ Icc (μ y - r y) (μ y + r y) →
      |l - l'| < d → |s - s'| < d → |t - t'| < d → |G y (l, s, t) - G y (l', s', t')| < ε1 := by
    intro y
    by_cases hy : y = xstar
    · exact ⟨1, one_pos, fun h => absurd hy h⟩
    obtain ⟨d, hd, h⟩ := (hGf y hy).1 ε1 hε1
    exact ⟨d, hd, fun _ => h⟩
  choose dG hdG hGuc using hκG
  obtain ⟨yκ, hyκ⟩ := Finite.exists_min dG
  set κGm := dG yκ
  have hκGm : 0 < κGm := hdG yκ
  set κ := min δ2m κGm
  have hκ : 0 < κ := lt_min hδ2m hκGm
  set c0 := min (δ1 / 2) κGm
  have hc0 : 0 < c0 := lt_min (by positivity) hκGm
  set ζ := ηT / 8
  have hζ : 0 < ζ := by positivity
  set E := Finset.univ.erase xstar with hEdef
  set Tt : ℕ → Fin M → ℝ := fun t y => T y (lam t y, θ t xstar, θ t y) with hTtdef
  set Gt : ℕ → Fin M → ℝ := fun t y => G y (lam t y, θ t xstar, θ t y) with hGtdef
  set Dsum : ℕ → ℝ := fun t => ∑ y ∈ E, Tt t y with hDdef
  -- the good event
  have hq : (0 : ℝ) < κ / 2 := by positivity
  have hgood : ∀ᶠ t in atTop,
      ((∀ y, y ≠ xstar → θ t xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) ∧
        θ t y ∈ Icc (μ y - r y) (μ y + r y)) ∧ (∀ v, |θ t v - μ v| < κ / 2)) ∧
      (∀ y, lam t y ∈ Icc l0 l1) ∧ argmaxSet (θ t) = {xstar} ∧ 0 < N t xstar ∧
      (∀ v, (t : ℝ) ≤ S v * N t v) ∧
      (balanceSum Fam (N t) (θ t) xstar ≤ 1 + ENNReal.ofReal ζ ∧
        1 ≤ balanceSum Fam (N t) (θ t) xstar + ENNReal.ofReal ζ) ∧
      (1 : ℝ) / N t xstar < c0 ∧ 2 ≤ ρ * N t z := by
    have hT := (ENNReal.tendsto_nhds ENNReal.one_ne_top).1 hΔ (ENNReal.ofReal ζ)
      (ENNReal.ofReal_pos.2 hζ)
    have e1 : ∀ᶠ t in atTop, ∀ y, y ≠ xstar → θ t xstar ∈ Icc (μ xstar - r y) (μ xstar + r y) ∧
        θ t y ∈ Icc (μ y - r y) (μ y + r y) := by
      rw [eventually_all]; intro y
      by_cases hy : y = xstar
      · exact Eventually.of_forall fun _ h => absurd hy h
      filter_upwards [hlim xstar (Icc_mem_nhds (show μ xstar - r y < μ xstar by linarith [hr y])
          (show μ xstar < μ xstar + r y by linarith [hr y])),
        hlim y (Icc_mem_nhds (show μ y - r y < μ y by linarith [hr y])
          (show μ y < μ y + r y by linarith [hr y]))] with t h1 h2 _
      exact ⟨h1, h2⟩
    have e2 : ∀ᶠ t in atTop, ∀ v, |θ t v - μ v| < κ / 2 := by
      rw [eventually_all]; intro v
      filter_upwards [(Metric.tendsto_nhds.1 (hlim v)) (κ / 2) hq] with t ht
      rwa [Real.dist_eq] at ht
    have e3 : ∀ᶠ t : ℕ in atTop, (1 : ℝ) / N t xstar < c0 := by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / c0)
      filter_upwards [(hcons xstar).eventually_gt_atTop k] with t ht
      have hk' : (k : ℝ) < N t xstar := by exact_mod_cast ht
      have h0 : (0 : ℝ) < N t xstar := lt_of_le_of_lt (Nat.cast_nonneg _) hk'
      rw [div_lt_iff₀ h0]
      rw [div_lt_iff₀ hc0] at hk
      nlinarith
    have e4 : ∀ᶠ t : ℕ in atTop, 2 ≤ ρ * N t z := by
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / ρ)
      filter_upwards [(hcons z).eventually_gt_atTop k] with t ht
      have hk' : (k : ℝ) < N t z := by exact_mod_cast ht
      rw [div_lt_iff₀ hρ] at hk
      nlinarith
    filter_upwards [e1, e2, hlamI, harg, (hcons xstar).eventually_gt_atTop 0,
      eventually_all.2 hSe, hT, e3, e4] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨⟨h1, h2⟩, h3, h4, h5, h6, ⟨h7.2, tsub_le_iff_right.1 h7.1⟩, h8, h9⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hgood
  -- consequences at good times
  have hrep : ∀ t, n0 ≤ t → ∀ y, y ≠ xstar →
      rateE Fam xstar (root Fam (N t) (θ t) xstar y) (θ t xstar) /
          rateE Fam y (root Fam (N t) (θ t) xstar y) (θ t y) = ENNReal.ofReal (Tt t y) ∧
        gammaRate Fam (N t) (θ t) xstar y = ENNReal.ofReal ((N t xstar : ℝ) * Gt t y) := by
    intro t ht y hy
    have Gd := hn0 t ht
    exact (hP y hy).2.2.2.2 (N t) (θ t) (Gd.1.1 y hy).1 (Gd.1.1 y hy).2 (Gd.2.1 y)
  have hTnn : ∀ t, n0 ≤ t → ∀ y, y ≠ xstar → 0 ≤ Tt t y ∧ 0 ≤ Gt t y := by
    intro t ht y hy
    have Gd := hn0 t ht
    exact (hP y hy).2.2.2.1 _ ⟨Gd.2.1 y, (Gd.1.1 y hy).1, (Gd.1.1 y hy).2⟩
  have hDnear : ∀ t, n0 ≤ t → |Dsum t - 1| ≤ ζ := by
    intro t ht
    have Gd := hn0 t ht
    have hb : balanceSum Fam (N t) (θ t) xstar = ENNReal.ofReal (Dsum t) := by
      show ∑ y ∈ E, _ = _
      rw [Finset.sum_congr rfl (fun y hy => (hrep t ht y (Finset.ne_of_mem_erase hy)).1)]
      exact (ENNReal.ofReal_sum_of_nonneg (fun y hy => (hTnn t ht y (Finset.ne_of_mem_erase hy)).1)).symm
    obtain ⟨⟨h1, h2⟩, -⟩ := Gd.2.2.2.2.2
    rw [hb] at h1 h2
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hζ.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have hD0 : 0 ≤ Dsum t := Finset.sum_nonneg (fun y hy => (hTnn t ht y (Finset.ne_of_mem_erase hy)).1)
    rw [← ENNReal.ofReal_add hD0 hζ.le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [abs_le]; constructor <;> linarith
  have hsel : ∀ t, n0 ≤ t → ∀ v, xs t = v → v ≠ xstar → ∀ y, y ≠ xstar →
      Gt t v ≤ Gt t y := by
    intro t ht v hv hvx y hy
    have Gd := hn0 t ht
    have ha := Gd.2.2.1
    have hnot : ¬ 1 < balanceSum Fam (N t) (θ t) xstar := fun hb =>
      hvx (hv ▸ ((hxs t).2 xstar ha).1 hb)
    have h := (((hxs t).2 xstar ha).2 hnot).2 y hy
    rw [hv, (hrep t ht v hvx).2, (hrep t ht y hy).2,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (hTnn t ht y hy).2)] at h
    have hN : (0 : ℝ) < N t xstar := by exact_mod_cast Gd.2.2.2.1
    exact le_of_mul_le_mul_left h hN
  have hθc : ∀ t t', n0 ≤ t → n0 ≤ t' → ∀ v, |θ t v - θ t' v| < κ := by
    intro t t' ht ht' v
    have h1 := (hn0 t ht).1.2 v
    have h2 := (hn0 t' ht').1.2 v
    rw [abs_lt] at h1 h2 ⊢; constructor <;> linarith
  have hlamstep : ∀ t, n0 ≤ t → ∀ y, y ≠ xstar → xs t ≠ xstar →
      |lam (t + 1) y - lam t y| < c0 := by
    intro t ht y hy hxt
    have Gd := hn0 t ht
    have hs1 := sampleCount_succ' xs t xstar
    have hs2 := sampleCount_succ' xs t y
    have hst := lam_step (N t xstar) (N t y) (N (t + 1) xstar) (N (t + 1) y)
      (by simp only [N]; rw [hs1]; omega) (by simp only [N]; rw [hs1]; split_ifs <;> omega)
      (by simp only [N]; rw [hs2]; omega) (by simp only [N]; rw [hs2]; split_ifs <;> omega)
      (by
        simp only [N]; rw [hs1, hs2]
        split_ifs with h1 h2 <;> first | omega | exact absurd (h1.symm.trans h2) (Ne.symm hy))
      (by have := Gd.2.2.2.1; simp only [N] at this ⊢; omega)
    have hA0 : (0 : ℝ) < N t xstar := by exact_mod_cast Gd.2.2.2.1
    have h1 : 1 / ((N t xstar : ℝ) + N t y) ≤ 1 / (N t xstar : ℝ) :=
      one_div_le_one_div_of_le hA0 (by linarith [(Nat.cast_nonneg (N t y) : (0 : ℝ) ≤ _)])
    exact lt_of_le_of_lt hst (h1.trans_lt Gd.2.2.2.2.2.2.1)
  -- a late sample of `z`
  obtain ⟨m0, hm0, hm0z⟩ := exists_sample_ge xs z (hcons z) n0
  have hbig : ∀ᶠ n : ℕ in atTop, 4 / ε ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hbig, eventually_ge_atTop (m0 + 1)] with n hn hnm
  by_contra hno
  push Not at hno
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 4 / ε := by positivity
    linarith
  set t0 := Nat.findGreatest (fun m => xs m = z) n with ht0def
  have ht0z : xs t0 = z := Nat.findGreatest_spec (P := fun m => xs m = z) (by omega) hm0z
  have hm0t0 : m0 ≤ t0 := Nat.le_findGreatest (by omega) hm0z
  have ht0n : t0 ≤ n := Nat.findGreatest_le n
  have hafter : ∀ m, t0 < m → m ≤ n → xs m ≠ z := fun m h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun m => xs m = z) h1 h2
  have hn0t0 : n0 ≤ t0 := hm0.trans hm0t0
  have ht0lt : (t0 : ℝ) < (1 - ε) * n := by
    by_contra hc; push Not at hc
    exact hno t0 (le_trans (by nlinarith) hc) ht0n ht0z
  have ht0n' : t0 < n := by
    have : (t0 : ℝ) < n := by nlinarith
    exact_mod_cast this
  set t1 := t0 + 1 with ht1def
  have Gt0 := hn0 t0 hn0t0
  have Gn := hn0 n (by omega)
  have Gt1 := hn0 t1 (by omega)
  have hzx : z ≠ xstar := hz
  -- counts across the sample of `z` at `t0`
  have hc1 : ∀ v, v ≠ z → N t1 v = N t0 v := by
    intro v hv
    have := sampleCount_succ' xs t0 v
    simp only [N]; rw [this, if_neg (by rw [ht0z]; exact Ne.symm hv)]; rfl
  have hc1z : N t1 z = N t0 z + 1 := by
    have := sampleCount_succ' xs t0 z
    simp only [N]; rw [this, if_pos ht0z]
  have hzfrozen : ∀ t, t1 ≤ t → t ≤ n → N t z = N t1 z := fun t h1 h2 =>
    sampleCount_const_of xs z t1 t h1 (fun m hm1 hm2 => hafter m (by omega) (by omega))
  have hxmono : N t0 xstar ≤ N n xstar := sampleCount_mono'' xs xstar ht0n
  have hNt0x : (0 : ℝ) < N t0 xstar := by exact_mod_cast Gt0.2.2.2.1
  have hNnx : (0 : ℝ) < N n xstar := by exact_mod_cast Gn.2.2.2.1
  have hnz : N n z = N t0 z + 1 := by rw [hzfrozen n (by omega) le_rfl, hc1z]
  have hpair0 : ∀ v, v ≠ xstar → ((N t0 xstar : ℝ) + N t0 v ≤ t0) := by
    intro v hv
    have := sampleCount_pair_le' xs t0 xstar v (Ne.symm hv)
    exact_mod_cast this
  have hpairn : ∀ v, v ≠ xstar → ((N n xstar : ℝ) + N n v ≤ n) := by
    intro v hv
    have := sampleCount_pair_le' xs n xstar v (Ne.symm hv)
    exact_mod_cast this
  have ht0n_r : (t0 : ℝ) ≤ n := by exact_mod_cast ht0n
  -- step 1: some `y ∉ {x*, z}` gains a definite share between `t0` and `n`
  have hstep1 : ∃ y, y ≠ xstar ∧ y ≠ z ∧ lam t0 y + δ1 ≤ lam n y := by
    by_cases hcase : (N n xstar : ℝ) ≤ (1 + ρ) * N t0 xstar
    · -- few samples of `x*`: the window goes to the other suboptimal alternatives
      have hsumdiff : ∑ v, ((N n v : ℝ) - N t1 v) = (n : ℝ) - t1 := by
        rw [Finset.sum_sub_distrib]
        have h1 := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs n)
        have h2 := congrArg (Nat.cast : ℕ → ℝ) (sampleCount_sum xs t1)
        push_cast at h1 h2
        simp only [N]; rw [h1, h2]
      set F := E.erase z with hFdef
      have hzE : z ∈ E := Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩
      have hsplit : ∑ v, ((N n v : ℝ) - N t1 v) =
          ((N n xstar : ℝ) - N t1 xstar) + (((N n z : ℝ) - N t1 z) + ∑ v ∈ F, ((N n v : ℝ) - N t1 v)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xstar), ← Finset.add_sum_erase _ _ hzE]
      have hzd : (N n z : ℝ) - N t1 z = 0 := by
        rw [hzfrozen n (by omega) le_rfl, sub_self]
      have hxd : (N n xstar : ℝ) - N t1 xstar ≤ ρ * n := by
        rw [hc1 xstar (Ne.symm hz)]
        have : ρ * N t0 xstar ≤ ρ * n := mul_le_mul_of_nonneg_left
          (by linarith [hpair0 z hz, (Nat.cast_nonneg (N t0 z) : (0 : ℝ) ≤ _)]) hρ.le
        linarith
      have hwin : (n : ℝ) - t1 > ε * n - 1 := by
        simp only [t1]; push_cast; linarith
      have hF : ε * n / 2 ≤ ∑ v ∈ F, ((N n v : ℝ) - N t1 v) := by
        have hρn : ρ * n ≤ ε * n / 4 := by
          have : ρ ≤ ε / 4 := by
            simp only [ρ]
            exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
          have := mul_le_mul_of_nonneg_right this hnpos.le
          linarith
        have h4 : 4 ≤ ε * n := by rw [div_le_iff₀ hε] at hn; linarith
        linarith [hsumdiff, hsplit]
      have hFne : F.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hzE, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨y, hyF, hy⟩ : ∃ y ∈ F, ε * n / (2 * M) ≤ (N n y : ℝ) - N t1 y := by
        refine Finset.exists_le_of_sum_le (f := fun _ => ε * n / (2 * M))
          (g := fun v => (N n v : ℝ) - N t1 v) hFne ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (F.card : ℝ) ≤ M := by
          have := Finset.card_le_univ F
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        calc (F.card : ℝ) * (ε * n / (2 * M)) ≤ M * (ε * n / (2 * M)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ε * n / 2 := by field_simp
          _ ≤ _ := hF
      have hyz : y ≠ z := Finset.ne_of_mem_erase hyF
      have hyx : y ≠ xstar := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hyF)
      refine ⟨y, hyx, hyz, ?_⟩
      have hA : (n : ℝ) ≤ 2 * S xstar * N t0 xstar := by
        have h1 := Gn.2.2.2.2.1 xstar
        have h2 : S xstar * N n xstar ≤ S xstar * ((1 + ρ) * N t0 xstar) :=
          mul_le_mul_of_nonneg_left hcase (hS0 xstar).le
        have h3 : (1 + ρ) * (N t0 xstar : ℝ) ≤ 2 * N t0 xstar := by
          have := mul_le_mul_of_nonneg_right hρ1 hNt0x.le
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (hS0 xstar).le
        linarith
      have hgain := share_gain (N t0 xstar) (N n xstar) (N t0 y) (N n y) n (2 * S xstar) M ε ρ
        hnpos (by have := hS0 xstar; positivity) hM0 hε hρ.le le_rfl hρ1 hA (by exact_mod_cast hxmono)
        hcase (by rw [← hc1 y hyz]; exact hy) (Nat.cast_nonneg _)
        (by linarith [hpair0 y hyx, (Nat.cast_nonneg (N t0 xstar) : (0 : ℝ) ≤ _)])
        (by linarith [hpair0 y hyx]) (hpairn y hyx)
      have hδ1B : δ1 ≤ ε / (8 * M * (2 * S xstar)) := min_le_left _ _
      show (N t0 y : ℝ) / (N t0 xstar + N t0 y) + δ1 ≤ (N n y : ℝ) / (N n xstar + N n y)
      linarith
    · -- many samples of `x*`: the share of `z` drops, so another term must rise
      push Not at hcase
      have hdrop := share_drop (N t0 xstar) (N n xstar) (N t0 z) t0 (S xstar) (S z) ρ
        (by exact_mod_cast (lt_of_lt_of_le Gt0.2.2.2.1 (by
          have := sampleCount_pair_le' xs t0 xstar z (Ne.symm hz); simp only [N] at this ⊢; omega)))
        (hS0 xstar) (hS0 z) hρ (Gt0.2.2.2.2.1 xstar) (Gt0.2.2.2.2.1 z) Gt0.2.2.2.2.2.2.2 hcase.le
        (hpair0 z hz) (by
          have h1 := hpair0 z hz
          have hC1 : (1 : ℝ) ≤ N t0 z := by
            have h2 := Gt0.2.2.2.2.2.2.2
            have h3 : ρ * (N t0 z : ℝ) ≤ 1 * N t0 z :=
              mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg _)
            linarith
          have h3 : ρ * (N t0 xstar : ℝ) ≤ 1 * N t0 xstar :=
            mul_le_mul_of_nonneg_right hρ1 hNt0x.le
          linarith)
      have hlz : lam n z + δ3 ≤ lam t0 z := by
        show (N n z : ℝ) / (N n xstar + N n z) + δ3 ≤ (N t0 z : ℝ) / (N t0 xstar + N t0 z)
        rw [hnz]; push_cast; exact hdrop
      obtain ⟨bx0, bz0⟩ := Gt0.1.1 z hz
      obtain ⟨bxn, bzn⟩ := Gn.1.1 z hz
      have hTz1 := hTgap (lam n z) (θ t0 xstar) (θ t0 z) (lam t0 z) (Gn.2.1 z) bx0 bz0 (Gt0.2.1 z) hlz
      have hTz2 := hT2 z hz (lam n z) (θ n xstar) (θ n z) (lam n z) (θ t0 xstar) (θ t0 z)
        (Gn.2.1 z) bxn bzn (Gn.2.1 z) bx0 bz0 (by rw [sub_self, abs_zero]; exact hd2 z)
        ((hθc n t0 (by omega) hn0t0 xstar).trans_le ((min_le_left _ _).trans (hy2 z)))
        ((hθc n t0 (by omega) hn0t0 z).trans_le ((min_le_left _ _).trans (hy2 z)))
      have hTz : Tt n z ≤ Tt t0 z - ηT + ε2 := by
        show T z (lam n z, θ n xstar, θ n z) ≤ T z (lam t0 z, θ t0 xstar, θ t0 z) - ηT + ε2
        rw [abs_lt] at hTz2; linarith
      have hD1 := hDnear n (by omega)
      have hD0 := hDnear t0 hn0t0
      have hzE : z ∈ E := Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩
      set F := E.erase z with hFdef
      have hsplitD : ∀ t, Dsum t = Tt t z + ∑ y ∈ F, Tt t y := fun t =>
        (Finset.add_sum_erase _ _ hzE).symm
      have hF : ηT / 2 ≤ ∑ y ∈ F, (Tt n y - Tt t0 y) := by
        rw [Finset.sum_sub_distrib]
        have e1 := hsplitD n
        have e2 := hsplitD t0
        rw [abs_le] at hD1 hD0
        have : ε2 ≤ ηT / 8 := by
          simp only [ε2]
          exact div_le_div_of_nonneg_left hηT.le (by norm_num) (by linarith)
        simp only [ζ] at hD1 hD0
        linarith
      have hFne : F.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hzE, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨y, hyF, hy⟩ : ∃ y ∈ F, ηT / (2 * M) ≤ Tt n y - Tt t0 y := by
        refine Finset.exists_le_of_sum_le (f := fun _ => ηT / (2 * M))
          (g := fun v => Tt n v - Tt t0 v) hFne ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (F.card : ℝ) ≤ M := by
          have := Finset.card_le_univ F
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        calc (F.card : ℝ) * (ηT / (2 * M)) ≤ M * (ηT / (2 * M)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ηT / 2 := by field_simp
          _ ≤ _ := hF
      have hyz : y ≠ z := Finset.ne_of_mem_erase hyF
      have hyx : y ≠ xstar := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hyF)
      refine ⟨y, hyx, hyz, ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨by0, byy0⟩ := Gt0.1.1 y hyx
      obtain ⟨byn, byyn⟩ := Gn.1.1 y hyx
      have hd2y : δ2m ≤ d2 y := hy2 y
      have u1 := hT2 y hyx (lam n y) (θ n xstar) (θ n y) (lam n y) (θ t0 xstar) (θ t0 y)
        (Gn.2.1 y) byn byyn (Gn.2.1 y) by0 byy0 (by rw [sub_self, abs_zero]; exact hd2 y)
        ((hθc n t0 (by omega) hn0t0 xstar).trans_le ((min_le_left _ _).trans hd2y))
        ((hθc n t0 (by omega) hn0t0 y).trans_le ((min_le_left _ _).trans hd2y))
      have u2 : T y (lam n y, θ t0 xstar, θ t0 y) ≤ T y (lam t0 y, θ t0 xstar, θ t0 y) + ε2 := by
        rcases le_or_gt (lam n y) (lam t0 y) with h | h
        · have := (hTf y hyx).2.2 (lam n y) (θ t0 xstar) (θ t0 y) (lam t0 y) (Gn.2.1 y) by0 byy0
            (Gt0.2.1 y) h
          linarith
        · have := hT2 y hyx (lam n y) (θ t0 xstar) (θ t0 y) (lam t0 y) (θ t0 xstar) (θ t0 y)
            (Gn.2.1 y) by0 byy0 (Gt0.2.1 y) by0 byy0
            (by rw [abs_lt]; constructor <;> linarith [min_le_right δB δ2m])
            (by rw [sub_self, abs_zero]; exact hd2 y) (by rw [sub_self, abs_zero]; exact hd2 y)
          rw [abs_lt] at this; linarith
      have hlt : Tt n y - Tt t0 y < ηT / (2 * M) := by
        show T y (lam n y, θ n xstar, θ n y) - T y (lam t0 y, θ t0 xstar, θ t0 y) < ηT / (2 * M)
        rw [abs_lt] at u1
        have : 2 * ε2 < ηT / (2 * M) := by
          have e : 2 * ε2 = ηT / (2 * M) / 2 := by simp only [ε2]; field_simp; ring
          rw [e]; have : 0 < ηT / (2 * M) := by positivity
          linarith
        linarith
      linarith
  obtain ⟨y, hyx, hyz, hly⟩ := hstep1
  -- step 2: the last sample `ty` of `y` before `n`
  have hNy : N t0 y < N n y := by
    by_contra hc
    push Not at hc
    have heq : N n y = N t0 y := le_antisymm hc (sampleCount_mono'' xs y ht0n)
    have : lam n y ≤ lam t0 y := by
      show (N n y : ℝ) / (N n xstar + N n y) ≤ (N t0 y : ℝ) / (N t0 xstar + N t0 y)
      rw [heq]
      exact share_anti _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hxmono) (Nat.cast_nonneg _)
    linarith
  have hexy : ∃ m, t1 ≤ m ∧ m < n ∧ xs m = y := by
    by_contra hc
    push Not at hc
    have := sampleCount_const_of xs y t1 n (by omega) (fun m h1 h2 => hc m h1 h2)
    have h2 := hc1 y hyz
    simp only [N] at h2 hNy
    omega
  obtain ⟨m1, hm11, hm12, hm1y⟩ := hexy
  set ty := Nat.findGreatest (fun m => xs m = y) (n - 1) with htydef
  have htyy : xs ty = y := Nat.findGreatest_spec (P := fun m => xs m = y) (by omega) hm1y
  have hm1ty : m1 ≤ ty := Nat.le_findGreatest (by omega) hm1y
  have htyn : ty ≤ n - 1 := Nat.findGreatest_le _
  have htyafter : ∀ m, ty < m → m ≤ n - 1 → xs m ≠ y := fun m h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun m => xs m = y) h1 h2
  have hn0ty : n0 ≤ ty := by omega
  have Gty := hn0 ty hn0ty
  have Gty1 := hn0 (ty + 1) (by omega)
  have hyfrozen : N n y = N (ty + 1) y :=
    sampleCount_const_of xs y (ty + 1) n (by omega) (fun m h1 h2 => htyafter m (by omega) (by omega))
  have hlam1 : lam n y ≤ lam (ty + 1) y := by
    show (N n y : ℝ) / (N n xstar + N n y) ≤ (N (ty + 1) y : ℝ) / (N (ty + 1) xstar + N (ty + 1) y)
    rw [hyfrozen]
    exact share_anti _ _ _ (Nat.cast_nonneg _)
      (by exact_mod_cast sampleCount_mono'' xs xstar (by omega : ty + 1 ≤ n)) (Nat.cast_nonneg _)
  have hlam2 := hlamstep ty hn0ty y hyx (by rw [htyy]; exact hyx)
  have hc0δ : c0 ≤ δ1 / 2 := min_le_left _ _
  have hlty : lam t0 y + δ1 / 2 ≤ lam ty y := by
    rw [abs_lt] at hlam2; linarith
  -- step 3: comparisons of `Γ` at `t0` and `ty`
  have hG0 : Gt t0 z ≤ Gt t0 y := hsel t0 hn0t0 z ht0z hz y hyx
  have hGty : Gt ty y ≤ Gt ty z := hsel ty hn0ty y htyy hyx z hz
  have hzty : lam ty z ≤ lam t1 z := by
    show (N ty z : ℝ) / (N ty xstar + N ty z) ≤ (N t1 z : ℝ) / (N t1 xstar + N t1 z)
    rw [hzfrozen ty (by omega) (by omega)]
    exact share_anti _ _ _ (Nat.cast_nonneg _)
      (by exact_mod_cast sampleCount_mono'' xs xstar (by omega : t1 ≤ ty)) (Nat.cast_nonneg _)
  have hz01 := hlamstep t0 hn0t0 z hz (by rw [ht0z]; exact hz)
  obtain ⟨bz0, bzz0⟩ := Gt0.1.1 z hz
  obtain ⟨bzt, bzzt⟩ := Gty.1.1 z hz
  obtain ⟨by0, byy0⟩ := Gt0.1.1 y hyx
  obtain ⟨byt, byyt⟩ := Gty.1.1 y hyx
  have hκz : κ ≤ dG z := (min_le_right _ _).trans (hyκ z)
  have hκy : κ ≤ dG y := (min_le_right _ _).trans (hyκ y)
  have hc0κ : c0 ≤ dG z := (min_le_right _ _).trans (hyκ z)
  -- (a) `G_z` at `ty` is at most `G_z` at `t0` plus `2 ε1`
  have a1 := hGuc z hz (lam ty z) (θ ty xstar) (θ ty z) (lam ty z) (θ t0 xstar) (θ t0 z)
    (Gty.2.1 z) bzt bzzt (Gty.2.1 z) bz0 bzz0 (by rw [sub_self, abs_zero]; exact hdG z)
    ((hθc ty t0 hn0ty hn0t0 xstar).trans_le hκz) ((hθc ty t0 hn0ty hn0t0 z).trans_le hκz)
  have a2 := (hGf z hz).2.2 (lam ty z) (θ t0 xstar) (θ t0 z) (lam t1 z) (Gty.2.1 z) bz0 bzz0
    (Gt1.2.1 z) hzty
  have a3 := hGuc z hz (lam t1 z) (θ t0 xstar) (θ t0 z) (lam t0 z) (θ t0 xstar) (θ t0 z)
    (Gt1.2.1 z) bz0 bzz0 (Gt0.2.1 z) bz0 bzz0 (hz01.trans_le hc0κ)
    (by rw [sub_self, abs_zero]; exact hdG z) (by rw [sub_self, abs_zero]; exact hdG z)
  -- (b) `G_y` at `ty` is at least `G_y` at `t0` plus `ηGm - ε1`
  have b1 := hGuc y hyx (lam ty y) (θ ty xstar) (θ ty y) (lam ty y) (θ t0 xstar) (θ t0 y)
    (Gty.2.1 y) byt byyt (Gty.2.1 y) by0 byy0 (by rw [sub_self, abs_zero]; exact hdG y)
    ((hθc ty t0 hn0ty hn0t0 xstar).trans_le hκy) ((hθc ty t0 hn0ty hn0t0 y).trans_le hκy)
  have b2 := hGgap y hyx (lam t0 y) (θ t0 xstar) (θ t0 y) (lam ty y) (Gt0.2.1 y) by0 byy0
    (Gty.2.1 y) hlty
  have hηy : ηGm ≤ ηG y := hyG y
  rw [abs_lt] at a1 a3 b1
  have hGz : Gt ty z ≤ Gt t0 z + 2 * ε1 := by
    show G z (lam ty z, θ ty xstar, θ ty z) ≤ G z (lam t0 z, θ t0 xstar, θ t0 z) + 2 * ε1
    linarith
  have hGy : Gt t0 y + ηGm - ε1 ≤ Gt ty y := by
    show G y (lam t0 y, θ t0 xstar, θ t0 y) + ηGm - ε1 ≤ G y (lam ty y, θ ty xstar, θ ty y)
    linarith
  have : ηGm ≤ 3 * ε1 := by linarith
  simp only [ε1] at this
  linarith

