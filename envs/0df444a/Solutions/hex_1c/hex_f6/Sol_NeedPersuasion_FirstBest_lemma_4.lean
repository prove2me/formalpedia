-- Prove2me | solution 1 for NeedPersuasion.FirstBest.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:09.41234+00:00
-- url     : https://prove2.me/submissions/b457afea-723f-4eb5-8faf-db7bfac9392b

import Mathlib
import Definitions.hex_1e.hex_54.Def_NeedPersuasion_FirstBest_Model
import Definitions.hex_f3.hex_07.Def_NeedPersuasion_FirstBest_Objects

open NeedPersuasion.FirstBest

namespace NPL4

lemma uL_lower (M : Model) (hM : M.Standing) (k : ℕ) :
    M.uL 0 - k * (M.uL 0 - M.uL 1) ≤ M.uL k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hconv⟩ := hM
  induction k with
  | zero => simp
  | succ n ih =>
    have := hconv (Nat.zero_le n)
    simp only at this
    push_cast
    linarith

lemma uL_upper (M : Model) (hM : M.Standing) (k : ℕ) : M.uL k ≤ M.uL 0 :=
  hM.2.2.2.2.2.2.2.1.antitone (Nat.zero_le k)

lemma summable_uL (M : Model) (hM : M.Standing) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k => r ^ k * M.uL k) := by
  have hd : 0 ≤ M.uL 0 - M.uL 1 := by
    have := hM.2.2.2.2.2.2.2.1 (Nat.zero_lt_one); linarith
  have h1 : Summable (fun k : ℕ => r ^ k * |M.uL 0|) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right _
  have h2 : Summable (fun k : ℕ => ((k : ℝ) * r ^ k) * (M.uL 0 - M.uL 1)) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
    simp only [pow_one] at this
    exact this.mul_right _
  refine Summable.of_norm_bounded (h1.add h2) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 k)]
  have hl := uL_lower M hM k
  have hu := uL_upper M hM k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
  have : |M.uL k| ≤ |M.uL 0| + k * (M.uL 0 - M.uL 1) := by
    rw [abs_le]; constructor
    · have := neg_abs_le (M.uL 0); nlinarith
    · have := le_abs_self (M.uL 0); nlinarith
  calc r ^ k * |M.uL k| ≤ r ^ k * (|M.uL 0| + k * (M.uL 0 - M.uL 1)) :=
        mul_le_mul_of_nonneg_left this hrk
    _ = _ := by ring

lemma g_hasSum (M : Model) (hM : M.Standing) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k => (1 - x) * x ^ k * M.uL k) (g M x) := by
  have hs := (summable_uL M hM x hx0 hx1).mul_left (1 - x)
  have : (fun k => (1 - x) * x ^ k * M.uL k) = (fun k => (1 - x) * (x ^ k * M.uL k)) := by
    funext k; ring
  rw [this]
  unfold g
  rw [← this]
  rw [this]; exact hs.hasSum

lemma g_diff_hasSum (M : Model) (hM : M.Standing) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun j => x ^ (j + 1) * (M.uL j - M.uL (j + 1))) (M.uL 0 - g M x) := by
  have hanti := hM.2.2.2.2.2.2.2.1
  have hnn : ∀ j, 0 ≤ x ^ (j + 1) * (M.uL j - M.uL (j + 1)) := fun j =>
    mul_nonneg (pow_nonneg hx0 _) (by have := hanti (Nat.lt_succ_self j); linarith)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hid : ∀ N : ℕ, ∑ j ∈ Finset.range N, x ^ (j + 1) * (M.uL j - M.uL (j + 1)) =
      M.uL 0 - ((∑ k ∈ Finset.range N, (1 - x) * x ^ k * M.uL k) + x ^ N * M.uL N) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  simp_rw [hid]
  have h1 := (g_hasSum M hM x hx0 hx1).tendsto_sum_nat
  have h2 := (summable_uL M hM x hx0 hx1).tendsto_atTop_zero
  have := (h1.add h2)
  simpa using (tendsto_const_nhds (x := M.uL 0)).sub this

lemma g_strictAnti (M : Model) (hM : M.Standing) (x y : ℝ) (hx0 : 0 ≤ x) (hxy : x < y)
    (hy1 : y < 1) : g M y < g M x := by
  have hanti := hM.2.2.2.2.2.2.2.1
  have h := hasSum_lt (f := fun j => x ^ (j + 1) * (M.uL j - M.uL (j + 1)))
    (g := fun j => y ^ (j + 1) * (M.uL j - M.uL (j + 1))) (i := 0) ?_ ?_
    (g_diff_hasSum M hM x hx0 (by linarith)) (g_diff_hasSum M hM y (by linarith) hy1)
  · linarith
  · intro j
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxy.le _)
      (by have := hanti (Nat.lt_succ_self j); linarith)
  · simp only [zero_add, pow_one]
    exact mul_lt_mul_of_pos_right hxy (by have := hanti (Nat.lt_succ_self 0); linarith)


lemma lamH_lt_one (M : Model) (hM : M.Standing) : M.lamH < 1 := by
  obtain ⟨h1, -, h3, -⟩ := hM
  unfold Model.lam at h3; linarith

lemma ni_tsum (M : Model) (p : ℝ) :
    ∑' n, niDist M p n * M.uL n = g M (M.lamL * p + M.lamH) := by
  unfold g niDist; congr 1

lemma ni_succ (M : Model) (p : ℝ) (n : ℕ) :
    niDist M p (n + 1) = (M.lamL * p + M.lamH) * niDist M p n := by
  unfold niDist; ring

lemma ni_r_lt_one (M : Model) (hM : M.Standing) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hAP : niDist M p ∈ PiAP M) : M.lamL * p + M.lamH < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := hM
  unfold Model.lam at h3
  have hle : M.lamL * p + M.lamH ≤ 1 := by nlinarith [hp.2]
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : niDist M p = fun _ => 0 := by funext n; unfold niDist; rw [h]; ring
    have := hAP.2.1
    rw [hz] at this
    have := this.unique hasSum_zero
    norm_num at this

lemma ni_mem_AP (M : Model) (hM : M.Standing) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : M.lamL * p + M.lamH < 1)
    (hH : Summable (fun k => (M.lamL * p + M.lamH) ^ k * M.uH k)) : niDist M p ∈ PiAP M := by
  have hM' := hM
  obtain ⟨h1, h2, h3, -⟩ := hM
  set r := M.lamL * p + M.lamH with hrdef
  have hr0 : 0 ≤ r := by nlinarith [hp.1]
  have hrH : M.lamH ≤ r := by nlinarith [hp.1]
  have hrL : r ≤ M.lam := by unfold Model.lam; nlinarith [hp.2]
  have hpos : ∀ n, 0 ≤ niDist M p n := fun n => by
    unfold niDist; exact mul_nonneg (by linarith) (pow_nonneg hr0 n)
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · have := (hasSum_geometric_of_lt_one hr0 hr).mul_left (1 - r)
    rw [mul_inv_cancel₀ (by linarith)] at this
    exact this
  · intro n
    rw [ni_succ]
    exact ⟨mul_le_mul_of_nonneg_right hrH (hpos n), mul_le_mul_of_nonneg_right hrL (hpos n)⟩
  · have := (summable_uL M hM' r hr0 hr).mul_left (1 - r)
    refine this.congr (fun n => ?_)
    unfold niDist; ring
  · have := hH.mul_left (1 - r)
    refine this.congr (fun n => ?_)
    unfold niDist; ring

lemma ni_eq_of (M : Model) (hM : M.Standing) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : M.lamL * p + M.lamH < 1)
    (hH : Summable (fun k => (M.lamL * p + M.lamH) ^ k * M.uH k))
    (hJ : 0 < p → 0 ≤ g M (M.lamL * p + M.lamH))
    (hLv : p < 1 → g M (M.lamL * p + M.lamH) ≤ 0) : IsNIEquilibrium M p :=
  ⟨hp, ni_mem_AP M hM p hp hr hH, by rw [ni_tsum]; exact hJ, by rw [ni_tsum]; exact hLv⟩

lemma g_contOn (M : Model) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ContinuousOn (g M) (Set.Icc 0 ρ) := by
  unfold g
  refine continuousOn_tsum (u := fun n => ρ ^ n * |M.uL n|) (fun i => by fun_prop) ?_ ?_
  · refine (summable_uL M hM ρ hρ0 hρ1).abs.congr (fun n => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hρ0 n)]
  · intro n x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1 n),
      abs_of_nonneg (by linarith [hx.2] : (0:ℝ) ≤ 1 - x)]
    have : x ^ n ≤ ρ ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    have h1 : (1 - x) * x ^ n ≤ ρ ^ n := by
      calc (1 - x) * x ^ n ≤ 1 * x ^ n :=
            mul_le_mul_of_nonneg_right (by linarith [hx.1]) (pow_nonneg hx.1 n)
        _ ≤ ρ ^ n := by linarith
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

lemma g_neg_near_one (M : Model) (hM : M.Standing) (a : ℝ) (ha : a < 1) :
    ∃ x, a < x ∧ 0 ≤ x ∧ x < 1 ∧ g M x < 0 := by
  obtain ⟨K, hK⟩ := hM.2.2.2.2.2.1
  let P : ℝ → ℝ := fun x => M.uL 0 - ∑ j ∈ Finset.range K, x ^ (j + 1) * (M.uL j - M.uL (j + 1))
  have hP1 : P 1 = M.uL K := by
    simp only [P, one_pow, one_mul]
    rw [Finset.sum_range_sub']; ring
  have hc : Filter.Tendsto P (nhdsWithin 1 (Set.Iio 1)) (nhds (P 1)) :=
    ((by fun_prop : Continuous P).tendsto 1).mono_left nhdsWithin_le_nhds
  have hev := (hc.eventually (gt_mem_nhds (show P 1 < 0 by rw [hP1]; exact hK))).and
    (Ioo_mem_nhdsLT (show max a 0 < 1 from max_lt ha one_pos))
  obtain ⟨x, hx, hxI⟩ := hev.exists
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hxI.1.le
  refine ⟨x, lt_of_le_of_lt (le_max_left _ _) hxI.1, hx0, hxI.2, ?_⟩
  have hnn : ∀ j, 0 ≤ x ^ (j + 1) * (M.uL j - M.uL (j + 1)) := fun j =>
    mul_nonneg (pow_nonneg hx0 _)
      (by have := hM.2.2.2.2.2.2.2.1 (Nat.lt_succ_self j); linarith)
  have := sum_le_hasSum (Finset.range K) (fun j _ => hnn j) (g_diff_hasSum M hM x hx0 hxI.2)
  have : g M x ≤ P x := by simp only [P]; linarith
  linarith

end NPL4

open NPL4

theorem solution (M : Model) (hM : M.Standing) :
    (FiniteHWelfare M → ∃ p, IsNIEquilibrium M p) ∧
    (∀ p, IsNIEquilibrium M p → niDist M p ∈ PiSM M) ∧
    ((Summable (fun k => M.lam ^ k * M.uL k) ∧ 0 ≤ ∑' k, M.lam ^ k * M.uL k) →
      ∀ p, IsNIEquilibrium M p → p = 1) ∧
    ((Summable (fun k => M.lamH ^ k * M.uL k) ∧ ∑' k, M.lamH ^ k * M.uL k ≤ 0) →
      ∀ p, IsNIEquilibrium M p → p = 0) ∧
    (¬ (Summable (fun k => M.lam ^ k * M.uL k) ∧ 0 ≤ ∑' k, M.lam ^ k * M.uL k) →
      ¬ (Summable (fun k => M.lamH ^ k * M.uL k) ∧ ∑' k, M.lamH ^ k * M.uL k ≤ 0) →
      ∀ p, IsNIEquilibrium M p →
        p ∈ Set.Ioo (0 : ℝ) 1 ∧ HasSum (fun k => (M.lamL * p + M.lamH) ^ k * M.uL k) 0) := by
  have hM' := hM
  obtain ⟨hL, hH0, hlam, -⟩ := hM'
  have hlamdef : M.lam = M.lamL + M.lamH := rfl
  have hH1 := lamH_lt_one M hM
  -- g M x = (1 - x) * ∑' x^k uL k
  have hgform : ∀ x, g M x = (1 - x) * ∑' k, x ^ k * M.uL k := by
    intro x; unfold g; rw [← tsum_mul_left]; congr 1; funext k; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- existence
    intro hF
    by_cases h0 : g M M.lamH ≤ 0
    · refine ⟨0, ni_eq_of M hM 0 ⟨le_refl _, zero_le_one⟩ (by simpa using hH1)
        (by simpa using hF M.lamH hH0 hH1) (fun h => absurd h (lt_irrefl _))
        (fun _ => by simpa using h0)⟩
    by_cases h1 : M.lam < 1 ∧ 0 ≤ g M M.lam
    · have hr : M.lamL * 1 + M.lamH = M.lam := by rw [hlamdef]; ring
      refine ⟨1, ni_eq_of M hM 1 ⟨zero_le_one, le_refl _⟩ (by rw [hr]; exact h1.1)
        (by rw [hr]; exact hF _ (by linarith) h1.1) (fun _ => by rw [hr]; exact h1.2)
        (fun h => absurd h (lt_irrefl _))⟩
    push_neg at h0
    obtain ⟨ρ, hρH, hρ1, hρl, hgρ⟩ : ∃ ρ, M.lamH < ρ ∧ ρ < 1 ∧ ρ ≤ M.lam ∧ g M ρ < 0 := by
      by_cases hl1 : M.lam < 1
      · refine ⟨M.lam, by rw [hlamdef]; linarith, hl1, le_refl _, ?_⟩
        by_contra hc; push_neg at hc; exact h1 ⟨hl1, hc⟩
      · have hl1' : M.lam = 1 := by linarith
        obtain ⟨x, hx1, -, hx2, hx3⟩ := g_neg_near_one M hM M.lamH hH1
        exact ⟨x, hx1, hx2, by linarith, hx3⟩
    obtain ⟨r0, hr0I, hr0g⟩ := intermediate_value_Icc' hρH.le
      ((g_contOn M hM ρ (by linarith) hρ1).mono (Set.Icc_subset_Icc hH0 le_rfl))
      (show (0:ℝ) ∈ Set.Icc (g M ρ) (g M M.lamH) from ⟨hgρ.le, h0.le⟩)
    have hr : M.lamL * ((r0 - M.lamH) / M.lamL) + M.lamH = r0 := by field_simp; ring
    have hp : (r0 - M.lamH) / M.lamL ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hr0I.1]) hL.le
      · rw [div_le_one hL]; rw [hlamdef] at hρl; linarith [hr0I.2]
    refine ⟨_, ni_eq_of M hM _ hp (by rw [hr]; linarith [hr0I.2])
      (by rw [hr]; exact hF _ (by linarith [hr0I.1]) (by linarith [hr0I.2]))
      (fun _ => by rw [hr, hr0g]) (fun _ => by rw [hr, hr0g])⟩
  · -- in PiSM
    intro p hp
    refine ⟨hp.2.1, ?_, ?_⟩
    · have : joinVal M (niDist M p) = M.lamL * p * ∑' n, niDist M p n * M.uL n := by
        unfold joinVal; rw [← tsum_mul_left]; congr 1; funext n; rw [ni_succ]; ring
      rw [this]
      rcases hp.1.1.eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_nonneg (mul_nonneg hL.le h.le) (hp.2.2.1 h)
    · have : leaveVal M (niDist M p) = M.lamL * (1 - p) * ∑' n, niDist M p n * M.uL n := by
        unfold leaveVal; rw [← tsum_mul_left]; congr 1; funext n; rw [ni_succ, hlamdef]; ring
      rw [this]
      rcases hp.1.2.eq_or_lt with h | h
      · rw [h]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL.le (by linarith)) (hp.2.2.2 h)
  · -- part 3
    rintro ⟨hs, hnn⟩ p hp
    have hl1 : M.lam < 1 := by
      by_contra hc
      have h1 : M.lam = 1 := by linarith
      rw [h1] at hs
      simp only [one_pow, one_mul] at hs
      have ht := hs.tendsto_atTop_zero
      obtain ⟨K, hK⟩ := hM.2.2.2.2.2.1
      have hev : ∀ᶠ n in Filter.atTop, M.uL n ≤ M.uL K :=
        Filter.eventually_atTop.2 ⟨K, fun n hn => hM.2.2.2.2.2.2.2.1.antitone hn⟩
      have := le_of_tendsto ht hev
      linarith
    by_contra hp1
    have hp1' : p < 1 := lt_of_le_of_ne hp.1.2 hp1
    have hle := hp.2.2.2 hp1'
    rw [ni_tsum] at hle
    have hglam : 0 ≤ g M M.lam := by rw [hgform]; exact mul_nonneg (by linarith) hnn
    have hrl : M.lamL * p + M.lamH < M.lam := by rw [hlamdef]; nlinarith
    have := g_strictAnti M hM _ _ (by nlinarith [hp.1.1]) hrl hl1
    linarith
  · -- part 4
    rintro ⟨-, hnp⟩ p hp
    by_contra hp0
    have hp0' : 0 < p := lt_of_le_of_ne hp.1.1 (Ne.symm hp0)
    have hge := hp.2.2.1 hp0'
    rw [ni_tsum] at hge
    have hr1 := ni_r_lt_one M hM p hp.1 hp.2.1
    have hglam : g M M.lamH ≤ 0 := by
      rw [hgform]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hnp
    have := g_strictAnti M hM _ _ hH0 (by nlinarith) hr1
    linarith
  · -- part 5
    intro h3 h4 p hp
    have hr1 := ni_r_lt_one M hM p hp.1 hp.2.1
    have hr0 : 0 ≤ M.lamL * p + M.lamH := by nlinarith [hp.1.1]
    have hp0 : 0 < p := by
      rcases hp.1.1.eq_or_lt with h | h
      · exfalso
        subst h
        have hle := hp.2.2.2 one_pos
        rw [ni_tsum] at hle
        simp only [mul_zero, zero_add] at hle
        apply h4
        refine ⟨summable_uL M hM _ hH0 hH1, ?_⟩
        rw [hgform] at hle
        by_contra hc; push_neg at hc
        have : 0 < (1 - M.lamH) * ∑' k, M.lamH ^ k * M.uL k := mul_pos (by linarith) hc
        linarith
      · exact h
    have hp1 : p < 1 := by
      rcases hp.1.2.eq_or_lt with h | h
      · exfalso
        subst h
        have hge := hp.2.2.1 one_pos
        rw [ni_tsum] at hge
        have hr : M.lamL * 1 + M.lamH = M.lam := by rw [hlamdef]; ring
        rw [hr] at hge hr1
        apply h3
        refine ⟨summable_uL M hM _ (by linarith) hr1, ?_⟩
        rw [hgform] at hge
        by_contra hc; push_neg at hc
        have : (1 - M.lam) * ∑' k, M.lam ^ k * M.uL k < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hc
        linarith
      · exact h
    refine ⟨⟨hp0, hp1⟩, ?_⟩
    have hs := summable_uL M hM _ hr0 hr1
    have hg0 : g M (M.lamL * p + M.lamH) = 0 := by
      have a := hp.2.2.1 hp0; have b := hp.2.2.2 hp1; rw [ni_tsum] at a b; linarith
    rw [hgform] at hg0
    have : ∑' k, (M.lamL * p + M.lamH) ^ k * M.uL k = 0 := by
      rcases mul_eq_zero.1 hg0 with h | h
      · exfalso; linarith
      · exact h
    rw [← this]; exact hs.hasSum
