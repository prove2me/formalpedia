-- Prove2me | solution 1 for FoundationsRL.LSVI.regret_decomp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:08.789692+00:00
-- url     : https://prove2.me/submissions/0fbcb2d9-174a-4839-a382-ce1917cfee8d

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory
open FoundationsRL.LSVI

lemma RD_down (H : ℕ) (P : ℕ → Prop) (hbase : ∀ h, H < h → P h)
    (hstep : ∀ h, 1 ≤ h → h ≤ H → P (h + 1) → P h) : ∀ h, 1 ≤ h → P h := by
  intro h hh
  obtain ⟨k, hk⟩ : ∃ k, k = H + 1 - h := ⟨_, rfl⟩
  induction k generalizing h with
  | zero => exact hbase h (by omega)
  | succ k ih =>
    by_cases hHh : H < h
    · exact hbase h hHh
    · exact hstep h hh (by omega) (ih (h + 1) (by omega) (by omega))

section
variable {S A : Type*}

lemma RD_Qstar_le (M : EpisodicMDP S A) {H h : ℕ} (hh : h ≤ H) :
    M.Qstar H h = M.bellman h (M.Qstar H (h + 1)) := by
  rw [EpisodicMDP.Qstar, if_pos hh]

lemma RD_Qstar_gt (M : EpisodicMDP S A) {H h : ℕ} (hh : H < h) :
    M.Qstar H h = fun _ _ => 0 := by
  rw [EpisodicMDP.Qstar, if_neg (by omega)]

lemma RD_Qdet_le (M : EpisodicMDP S A) {H h : ℕ} (π : EpisodicMDP.DetPolicy S A) (hh : h ≤ H) :
    M.Qdet H π h = M.backup h (fun s' => M.Qdet H π (h + 1) s' (π (h + 1) s')) := by
  rw [EpisodicMDP.Qdet, if_pos hh]

lemma RD_Qdet_gt (M : EpisodicMDP S A) {H h : ℕ} (π : EpisodicMDP.DetPolicy S A) (hh : H < h) :
    M.Qdet H π h = fun _ _ => 0 := by
  rw [EpisodicMDP.Qdet, if_neg (by omega)]

lemma RD_summ (p : PMF S) (V : S → ℝ) (C : ℝ) (hV : ∀ s, |V s| ≤ C) :
    Summable fun s => (p s).toReal * V s := by
  have hp : Summable fun s => (p s).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_norm_bounded (hp.mul_left C) (fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
  exact mul_le_mul_of_nonneg_right (hV s) ENNReal.toReal_nonneg

lemma RD_mean_nonneg {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) {h : ℕ} (hh : h ∈ Finset.Icc 1 H) (x : S) (b : A) :
    0 ≤ M.meanReward h x b := by
  unfold EpisodicMDP.meanReward
  apply integral_nonneg_of_ae
  have h2 : ∀ᵐ y ∂(M.R h x b), y ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_iff (p := fun y => y ∈ Set.Icc (0 : ℝ) 1)).2 (hM.reward_mem h hh x b)
  filter_upwards [h2] with y hy using hy.1

lemma RD_Qstar_nonneg {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) : ∀ h, 1 ≤ h → ∀ x b, 0 ≤ M.Qstar H h x b := by
  refine RD_down H _ (fun h hh x b => by rw [RD_Qstar_gt M hh]) (fun h h1 hH ih x b => ?_)
  rw [RD_Qstar_le M hH]
  unfold EpisodicMDP.bellman EpisodicMDP.backup
  exact add_nonneg (RD_mean_nonneg M ϕ hM (Finset.mem_Icc.2 ⟨h1, hH⟩) x b)
    (tsum_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (Real.iSup_nonneg fun a => ih y a))

lemma RD_Qstar_le_one {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) : ∀ h, 1 ≤ h → ∀ x b, M.Qstar H h x b ≤ 1 := by
  intro h h1 x b
  by_cases hH : h ≤ H
  · exact hM.cumulative h (Finset.mem_Icc.2 ⟨h1, hH⟩) x b
  · rw [RD_Qstar_gt M (by omega)]; norm_num

lemma RD_Qdet_nonneg {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) (π : EpisodicMDP.DetPolicy S A) :
    ∀ h, 1 ≤ h → ∀ x b, 0 ≤ M.Qdet H π h x b := by
  refine RD_down H _ (fun h hh x b => by rw [RD_Qdet_gt M π hh]) (fun h h1 hH ih x b => ?_)
  rw [RD_Qdet_le M π hH]
  unfold EpisodicMDP.backup
  exact add_nonneg (RD_mean_nonneg M ϕ hM (Finset.mem_Icc.2 ⟨h1, hH⟩) x b)
    (tsum_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (ih y _))

lemma RD_iSup_bdd {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) (h : ℕ) (h1 : 1 ≤ h) (y : S) :
    |⨆ a, M.Qstar H h y a| ≤ 1 :=
  abs_le.2 ⟨by linarith [Real.iSup_nonneg fun a => RD_Qstar_nonneg M ϕ hM h h1 y a],
    Real.iSup_le (fun a => RD_Qstar_le_one M ϕ hM h h1 y a) zero_le_one⟩

lemma RD_Qdet_le_Qstar {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) (π : EpisodicMDP.DetPolicy S A) :
    ∀ h, 1 ≤ h → ∀ x b, M.Qdet H π h x b ≤ M.Qstar H h x b := by
  refine RD_down H _ (fun h hh x b => by rw [RD_Qstar_gt M hh, RD_Qdet_gt M π hh])
    (fun h h1 hH ih x b => ?_)
  rw [RD_Qstar_le M hH, RD_Qdet_le M π hH]
  unfold EpisodicMDP.bellman EpisodicMDP.backup
  apply add_le_add le_rfl
  refine Summable.tsum_le_tsum (fun y => ?_) (RD_summ _ _ 1 fun y => ?_)
    (RD_summ _ _ 1 fun y => RD_iSup_bdd M ϕ hM (h + 1) (by omega) y)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    refine (ih y _).trans (le_ciSup ⟨1, ?_⟩ _)
    rintro _ ⟨a, rfl⟩
    exact RD_Qstar_le_one M ϕ hM (h + 1) (by omega) y a
  · exact abs_le.2 ⟨by linarith [RD_Qdet_nonneg M ϕ hM π (h + 1) (by omega) y (π (h + 1) y)],
      (ih y _).trans (RD_Qstar_le_one M ϕ hM (h + 1) (by omega) y _)⟩

lemma RD_Qdet_abs {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) (π : EpisodicMDP.DetPolicy S A) (h : ℕ) (h1 : 1 ≤ h) (y : S) (b : A) :
    |M.Qdet H π h y b| ≤ 1 := by
  have h0 := RD_Qdet_nonneg M ϕ hM π h h1 y b
  have h2 := (RD_Qdet_le_Qstar M ϕ hM π h h1 y b).trans (RD_Qstar_le_one M ϕ hM h h1 y b)
  exact abs_le.2 ⟨by linarith, h2⟩

lemma RD_episode {d H : ℕ} (M : EpisodicMDP S A) (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (hM : IsLowRank M H ϕ) (π : EpisodicMDP.DetPolicy S A) (st : ℕ → S)
    (Q : ℕ → S → A → ℝ) (F : ℕ → ℝ)
    (hQ1 : ∀ h x b, Q h x b ≤ 1)
    (hQgt : ∀ h, H < h → ∀ x b, Q h x b = 0)
    (hopt : ∀ h ∈ Finset.Icc 1 H, ∀ x b, M.Qstar H h x b ≤ Q h x b)
    (hgreedy : ∀ h ∈ Finset.Icc 1 H, ∀ x b, Q h x b ≤ Q h x (π h x))
    (hres : ∀ h ∈ Finset.Icc 1 H,
      Q h (st h) (π h (st h)) - M.bellman h (Q (h + 1)) (st h) (π h (st h)) ≤ F h) :
    M.optValue H - M.valueDet H π ≤
      ∑ h ∈ Finset.Icc 1 H, min 1 (F h) +
      ∑ h ∈ Finset.range H,
        (if h = 0 then
          (∑' y, (M.d1 y).toReal *
              clip01 (Q 1 y (π 1 y) - M.Qdet H π 1 y (π 1 y))) -
            clip01 (Q 1 (st 1) (π 1 (st 1)) - M.Qdet H π 1 (st 1) (π 1 (st 1)))
        else
          (∑' y, (M.P h (st h) (π h (st h)) y).toReal *
              clip01 (Q (h + 1) y (π (h + 1) y) - M.Qdet H π (h + 1) y (π (h + 1) y))) -
            clip01 (Q (h + 1) (st (h + 1)) (π (h + 1) (st (h + 1))) -
              M.Qdet H π (h + 1) (st (h + 1)) (π (h + 1) (st (h + 1))))) := by

  have hopt' : ∀ h, 1 ≤ h → ∀ x b, M.Qstar H h x b ≤ Q h x b := by
    intro h h1 x b
    by_cases hH : h ≤ H
    · exact hopt h (Finset.mem_Icc.2 ⟨h1, hH⟩) x b
    · rw [RD_Qstar_gt M (by omega), hQgt h (by omega)]
  have hgreedy' : ∀ h, 1 ≤ h → ∀ x b, Q h x b ≤ Q h x (π h x) := by
    intro h h1 x b
    by_cases hH : h ≤ H
    · exact hgreedy h (Finset.mem_Icc.2 ⟨h1, hH⟩) x b
    · rw [hQgt h (by omega), hQgt h (by omega)]
  have hQnn : ∀ h, 1 ≤ h → ∀ x b, 0 ≤ Q h x b := fun h h1 x b =>
    (RD_Qstar_nonneg M ϕ hM h h1 x b).trans (hopt' h h1 x b)
  have hsup : ∀ h, 1 ≤ h → ∀ x, ⨆ b, Q h x b = Q h x (π h x) := by
    intro h h1 x
    have : Nonempty A := ⟨π h x⟩
    refine le_antisymm (ciSup_le fun b => hgreedy' h h1 x b) (le_ciSup ⟨1, ?_⟩ _)
    rintro _ ⟨b, rfl⟩; exact hQ1 h x b
  set g : ℕ → S → ℝ := fun h x => clip01 (Q h x (π h x) - M.Qdet H π h x (π h x)) with hgdef
  have hD0 : ∀ h, 1 ≤ h → ∀ x, 0 ≤ Q h x (π h x) - M.Qdet H π h x (π h x) := fun h h1 x => by
    linarith [RD_Qdet_le_Qstar M ϕ hM π h h1 x (π h x), hopt' h h1 x (π h x)]
  have hD1 : ∀ h, 1 ≤ h → ∀ x, Q h x (π h x) - M.Qdet H π h x (π h x) ≤ 1 := fun h h1 x => by
    linarith [RD_Qdet_nonneg M ϕ hM π h h1 x (π h x), hQ1 h x (π h x)]
  have hg : ∀ h, 1 ≤ h → ∀ x, g h x = Q h x (π h x) - M.Qdet H π h x (π h x) := by
    intro h h1 x
    simp only [hgdef, clip01]
    rw [min_eq_left (hD1 h h1 x), max_eq_right (hD0 h h1 x)]
  have hgb : ∀ h, 1 ≤ h → ∀ x, |g h x| ≤ 1 := fun h h1 x => by
    rw [hg h h1 x]; exact abs_le.2 ⟨by linarith [hD0 h h1 x], hD1 h h1 x⟩

  have hbell : ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      M.bellman h (Q (h + 1)) x b - M.Qdet H π h x b =
        ∑' y, (M.P h x b y).toReal * g (h + 1) y := by
    intro h hh x b
    obtain ⟨h1, hH⟩ := Finset.mem_Icc.1 hh
    rw [RD_Qdet_le M π hH]
    unfold EpisodicMDP.bellman EpisodicMDP.backup
    simp_rw [hsup (h + 1) (by omega)]
    rw [add_sub_add_left_eq_sub, ← Summable.tsum_sub
      (RD_summ _ _ 1 fun y => abs_le.2 ⟨by linarith [hQnn (h + 1) (by omega) y (π (h + 1) y)],
        hQ1 _ _ _⟩)
      (RD_summ _ _ 1 fun y => RD_Qdet_abs M ϕ hM π (h + 1) (by omega) y _)]
    congr 1; funext y; rw [hg (h + 1) (by omega) y]; ring

  have hres' : ∀ h ∈ Finset.Icc 1 H,
      Q h (st h) (π h (st h)) - M.bellman h (Q (h + 1)) (st h) (π h (st h)) ≤ min 1 (F h) := by
    intro h hh
    obtain ⟨h1, hH⟩ := Finset.mem_Icc.1 hh
    refine le_min ?_ (hres h hh)
    have hb : 0 ≤ M.bellman h (Q (h + 1)) (st h) (π h (st h)) := by
      unfold EpisodicMDP.bellman EpisodicMDP.backup
      exact add_nonneg (RD_mean_nonneg M ϕ hM hh _ _) (tsum_nonneg fun y =>
        mul_nonneg ENNReal.toReal_nonneg (Real.iSup_nonneg fun a => hQnn (h + 1) (by omega) y a))
    linarith [hQ1 h (st h) (π h (st h))]
  have hgH : ∀ y, g (H + 1) y = 0 := fun y => by
    simp only [hgdef, hQgt (H + 1) (by omega), RD_Qdet_gt M π (show H < H + 1 by omega), clip01]
    norm_num

  have htel : ∀ k, 1 ≤ k → k ≤ H → g k (st k) ≤
      ∑ h ∈ Finset.Ico k (H + 1), min 1 (F h) +
      ∑ h ∈ Finset.Ico k H, ((∑' y, (M.P h (st h) (π h (st h)) y).toReal * g (h + 1) y) -
        g (h + 1) (st (h + 1))) := by
    refine RD_down H _ (fun k hk hk' => absurd hk' (by omega)) (fun k k1 kH ih _ => ?_)
    have hk : k ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨k1, kH⟩
    have e1 : g k (st k) = (Q k (st k) (π k (st k)) -
        M.bellman k (Q (k + 1)) (st k) (π k (st k))) +
        ∑' y, (M.P k (st k) (π k (st k)) y).toReal * g (k + 1) y := by
      rw [← hbell k hk, hg k k1]; ring
    rw [e1, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rcases eq_or_lt_of_le kH with hkH | hkH
    · subst hkH
      simp only [hgH, mul_zero, tsum_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
      linarith [hres' k hk, show ∑ h ∈ Finset.Ico (k + 1) (k + 1), min 1 (F h) = 0 by simp]
    · rw [Finset.sum_eq_sum_Ico_succ_bot hkH]
      have := ih hkH
      linarith [hres' k hk]

  rcases Nat.eq_zero_or_pos H with hH0 | hHpos
  · subst hH0
    simp only [EpisodicMDP.optValue, EpisodicMDP.valueDet, EpisodicMDP.Vstar,
      RD_Qstar_gt M (show 0 < 1 by omega), RD_Qdet_gt M π (show 0 < 1 by omega),
      Real.iSup_const_zero, mul_zero, tsum_zero, sub_zero]
    simp
  have hfirst : M.optValue H - M.valueDet H π ≤ ∑' y, (M.d1 y).toReal * g 1 y := by
    unfold EpisodicMDP.optValue EpisodicMDP.valueDet EpisodicMDP.Vstar
    rw [← Summable.tsum_sub (RD_summ _ _ 1 fun y => RD_iSup_bdd M ϕ hM 1 le_rfl y)
      (RD_summ _ _ 1 fun y => RD_Qdet_abs M ϕ hM π 1 le_rfl y _)]
    refine Summable.tsum_le_tsum (fun y => ?_) ?_ (RD_summ _ _ 1 fun y => hgb 1 le_rfl y)
    · rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      rw [hg 1 le_rfl y]
      have : Nonempty A := ⟨π 1 y⟩
      have : ⨆ a, M.Qstar H 1 y a ≤ Q 1 y (π 1 y) :=
        ciSup_le fun a => (hopt' 1 le_rfl y a).trans (hgreedy' 1 le_rfl y a)
      linarith
    · exact (RD_summ _ _ 1 fun y => RD_iSup_bdd M ϕ hM 1 le_rfl y).sub
        (RD_summ _ _ 1 fun y => RD_Qdet_abs M ϕ hM π 1 le_rfl y _)
  have ht1 := htel 1 le_rfl hHpos
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hHpos, if_pos rfl,
    ← Finset.Ico_add_one_right_eq_Icc]
  have hrest : ∑ h ∈ Finset.Ico (0 + 1) H,
      (if h = 0 then
          (∑' y, (M.d1 y).toReal *
              clip01 (Q 1 y (π 1 y) - M.Qdet H π 1 y (π 1 y))) -
            clip01 (Q 1 (st 1) (π 1 (st 1)) - M.Qdet H π 1 (st 1) (π 1 (st 1)))
        else
          (∑' y, (M.P h (st h) (π h (st h)) y).toReal *
              clip01 (Q (h + 1) y (π (h + 1) y) - M.Qdet H π (h + 1) y (π (h + 1) y))) -
            clip01 (Q (h + 1) (st (h + 1)) (π (h + 1) (st (h + 1))) -
              M.Qdet H π (h + 1) (st (h + 1)) (π (h + 1) (st (h + 1))))) =
      ∑ h ∈ Finset.Ico 1 H, ((∑' y, (M.P h (st h) (π h (st h)) y).toReal * g (h + 1) y) -
        g (h + 1) (st (h + 1))) := by
    apply Finset.sum_congr rfl
    intro h hh
    rw [if_neg (by simp at hh; omega)]
  rw [hrest]
  change M.optValue H - M.valueDet H π ≤ ∑ h ∈ Finset.Ico 1 (H + 1), min 1 (F h) +
    ((∑' y, (M.d1 y).toReal * g 1 y - g 1 (st 1)) +
      ∑ h ∈ Finset.Ico 1 H, ((∑' y, (M.P h (st h) (π h (st h)) y).toReal * g (h + 1) y) -
        g (h + 1) (st (h + 1))))
  linarith

end

theorem solution {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (R β : ℝ) (hR : 0 ≤ R)
    (hβ : β ≤ Real.sqrt R) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A)
    (htr : IsLSVITrace ϕ R (2 * Real.sqrt d) H T s r θhat pol)
    (herr : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      |inner ℝ (ϕ x b) (θhat t h) -
          M.bellman h (Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t (h + 1)) x b| ≤
        β * ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ x b))
    (hopt : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      M.Qstar H h x b ≤ Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t h x b) :
    regret M H T pol ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.Icc 1 H,
        min 1 (2 * Real.sqrt R *
          ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ (s t h) (pol t h (s t h)))) +
      ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H, regMart M ϕ R H s pol θhat t h := by
  unfold regret
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  have key := RD_episode M ϕ hM (pol t) (s t)
    (fun h => Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t h)
    (fun h => 2 * Real.sqrt R *
      ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ (s t h) (pol t h (s t h))))
    (fun h x b => by
      simp only [Qbar]; split_ifs
      · exact min_le_right _ _
      · norm_num)
    (fun h hh x b => by simp only [Qbar]; rw [if_neg (by omega)])
    (hopt t ht) (fun h hh => (htr t ht h hh).2.2)
    (fun h hh => by
      obtain ⟨h1, hH⟩ := Finset.mem_Icc.1 hh
      have he := herr t ht h hh (s t h) (pol t h (s t h))
      have hQ : Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t h (s t h) (pol t h (s t h)) ≤
          inner ℝ (ϕ (s t h) (pol t h (s t h))) (θhat t h) + Real.sqrt R *
            ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ (s t h) (pol t h (s t h))) := by
        simp only [Qbar]; rw [if_pos ⟨h1, hH⟩]; exact min_le_left _ _
      have he0 : 0 ≤ ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h)
          (ϕ (s t h) (pol t h (s t h))) := Real.sqrt_nonneg _
      have hbe := mul_le_mul_of_nonneg_right hβ he0
      have := (abs_le.1 he).2
      show _ - _ ≤ _
      linarith)
  exact key
