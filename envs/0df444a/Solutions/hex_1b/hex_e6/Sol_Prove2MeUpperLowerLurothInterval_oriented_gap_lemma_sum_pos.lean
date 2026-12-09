-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.oriented_gap_lemma_sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T12:02:14.021304+00:00
-- url     : https://prove2.me/submissions/228c23a5-00a3-47fa-b96b-2467eacb1af0

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

private lemma gap_disjoint_of_ne {C : Set ℝ} {ℓ r : ℝ} (hC : GapPresentation C ℓ r)
    {n₁ n₂ : ℕ} (hne : hC.gaps n₁ ≠ hC.gaps n₂) :
    Disjoint (Set.Ioo (hC.gaps n₁).1 (hC.gaps n₁).2) (Set.Ioo (hC.gaps n₂).1 (hC.gaps n₂).2) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1a : (hC.gaps n₁).1 ∉ Set.Ioo (hC.gaps n₂).1 (hC.gaps n₂).2 :=
    fun h => Set.disjoint_left.mp (hC.gap_disjoint n₂) h (hC.gap_endpoints n₁).1
  have h1b : (hC.gaps n₁).2 ∉ Set.Ioo (hC.gaps n₂).1 (hC.gaps n₂).2 :=
    fun h => Set.disjoint_left.mp (hC.gap_disjoint n₂) h (hC.gap_endpoints n₁).2
  have h2a : (hC.gaps n₂).1 ∉ Set.Ioo (hC.gaps n₁).1 (hC.gaps n₁).2 :=
    fun h => Set.disjoint_left.mp (hC.gap_disjoint n₁) h (hC.gap_endpoints n₂).1
  have h2b : (hC.gaps n₂).2 ∉ Set.Ioo (hC.gaps n₁).1 (hC.gaps n₁).2 :=
    fun h => Set.disjoint_left.mp (hC.gap_disjoint n₁) h (hC.gap_endpoints n₂).2
  simp only [Set.mem_Ioo, not_and, not_lt] at h1a h1b h2a h2b hx₁ hx₂
  have hle1 : (hC.gaps n₁).1 ≤ (hC.gaps n₂).1 := by
    by_contra hlt
    push_neg at hlt
    exact absurd (h1a hlt) (not_le.mpr (lt_trans hx₁.1 hx₂.2))
  have hle2 : (hC.gaps n₂).1 ≤ (hC.gaps n₁).1 := by
    by_contra hlt
    push_neg at hlt
    exact absurd (h2a hlt) (not_le.mpr (lt_trans hx₂.1 hx₁.2))
  have heq1 : (hC.gaps n₁).1 = (hC.gaps n₂).1 := le_antisymm hle1 hle2
  have hri1 : (hC.gaps n₁).2 ≤ (hC.gaps n₂).2 := by
    by_contra hlt
    push_neg at hlt
    have : (hC.gaps n₁).1 < (hC.gaps n₂).2 := heq1 ▸ hC.gap_lt n₂
    exact absurd (h2b this) (not_le.mpr hlt)
  have hri2 : (hC.gaps n₂).2 ≤ (hC.gaps n₁).2 := by
    by_contra hlt
    push_neg at hlt
    have : (hC.gaps n₂).1 < (hC.gaps n₁).2 := heq1 ▸ hC.gap_lt n₁
    exact absurd (h1b this) (not_le.mpr hlt)
  exact hne (Prod.ext heq1 (le_antisymm hri1 hri2))

private lemma gap_subset_hull {C : Set ℝ} {ℓ r : ℝ} (hC : GapPresentation C ℓ r) (n : ℕ) :
    Set.Ioo (hC.gaps n).1 (hC.gaps n).2 ⊆ Set.Icc hC.lo hC.hi := by
  intro x hx
  have h1 := hC.subset_hull (hC.gap_endpoints n).1
  have h2 := hC.subset_hull (hC.gap_endpoints n).2
  exact ⟨le_trans h1.1 hx.1.le, le_trans hx.2.le h2.2⟩

theorem solution (C D : Set ℝ) (ℓC rC ℓD rD t : ℝ)
    (hC_comp : IsCompact C) (hD_comp : IsCompact D)
    (hC : GapPresentation C ℓC rC) (hD : GapPresentation D ℓD rD)
    (h_inter : max hC.lo (t - hD.hi) ≤ min hC.hi (t - hD.lo))
    (h_no_contain_C : ∀ n, ¬ (hC.hi ≤ t - (hD.gaps n).1 ∧ t - (hD.gaps n).2 ≤ hC.lo))
    (h_no_contain_D : ∀ n, ¬ (t - hD.lo ≤ (hC.gaps n).2 ∧ (hC.gaps n).1 ≤ t - hD.hi))
    (hℓ_pos : 0 < ℓC ∧ 0 < ℓD) (hr_pos : 0 < rC ∧ 0 < rD)
    (hℓ : 1 ≤ ℓC * ℓD) (hr : 1 ≤ rC * rD) :
    t ∈ setSum C D := by
  by_contra hnot
  have hdisj : ∀ c ∈ C, ∀ d ∈ D, c ≠ t - d := by
    intro c hc d hd heq
    exact hnot ⟨c, hc, d, hd, by linarith⟩
  have hprod_ne : (C ×ˢ D).Nonempty := ⟨(hC.lo, hD.lo), hC.lo_mem, hD.lo_mem⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |p.1 - (t - p.2)|) (C ×ˢ D) :=
    (continuous_abs.comp (continuous_fst.sub (continuous_const.sub continuous_snd))).continuousOn
  obtain ⟨⟨c₀, d₀⟩, hcd₀, hmin⟩ := (hC_comp.prod hD_comp).exists_isMinOn hprod_ne hcont
  set δ : ℝ := |c₀ - (t - d₀)|
  have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hdisj c₀ hcd₀.1 d₀ hcd₀.2))
  have hdist_ge : ∀ c ∈ C, ∀ d ∈ D, δ ≤ |c - (t - d)| :=
    fun c hc d hd => hmin (show (c, d) ∈ C ×ˢ D from ⟨hc, hd⟩)
  -- Crossing predicates
  let T1 (n m : ℕ) : Prop :=
    (hC.gaps n).1 < t - (hD.gaps m).2 ∧ t - (hD.gaps m).2 < (hC.gaps n).2 ∧
    (hC.gaps n).2 < t - (hD.gaps m).1
  let T2 (n m : ℕ) : Prop :=
    t - (hD.gaps m).2 < (hC.gaps n).1 ∧ (hC.gaps n).1 < t - (hD.gaps m).1 ∧
    t - (hD.gaps m).1 < (hC.gaps n).2
  let Cross (s : Bool × ℕ × ℕ) : Prop :=
    if s.1 then T1 s.2.1 s.2.2 else T2 s.2.1 s.2.2
  -- Initial crossing
  have hinit : ∃ s : Bool × ℕ × ℕ, Cross s := by
    by_cases hcase : t - hD.hi ≤ hC.lo
    · have hmemD : t - hC.lo ∈ Set.Icc hD.lo hD.hi := by
        have h1 : hC.lo ≤ min hC.hi (t - hD.lo) := le_trans (le_max_left _ _) h_inter
        have h2 : hC.lo ≤ t - hD.lo := le_trans h1 (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hnotD : t - hC.lo ∉ D := fun h => hdisj hC.lo hC.lo_mem (t - hC.lo) h (by linarith)
      obtain ⟨m, hm⟩ := hD.cover_compl (t - hC.lo) hmemD hnotD
      have hvR_lt : t - (hD.gaps m).1 < hC.hi := by
        by_contra hge
        push_neg at hge
        exact h_no_contain_C m ⟨hge, by linarith [hm.2]⟩
      have hvR_mem : t - (hD.gaps m).1 ∈ Set.Icc hC.lo hC.hi := by
        exact ⟨by linarith [hm.1, hD.gap_lt m], hvR_lt.le⟩
      have hvR_notC : t - (hD.gaps m).1 ∉ C :=
        fun h => hdisj (t - (hD.gaps m).1) h (hD.gaps m).1 (hD.gap_endpoints m).1 (by linarith)
      obtain ⟨n, hn⟩ := hC.cover_compl (t - (hD.gaps m).1) hvR_mem hvR_notC
      have huL_ge : hC.lo ≤ (hC.gaps n).1 := (hC.subset_hull (hC.gap_endpoints n).1).1
      exact ⟨⟨false, n, m⟩, by dsimp [Cross, T2]; exact ⟨by linarith [hm.2, huL_ge], hn.1, hn.2⟩⟩
    · push_neg at hcase
      have hmemC : t - hD.hi ∈ Set.Icc hC.lo hC.hi := by
        have h1 : t - hD.hi ≤ min hC.hi (t - hD.lo) := le_trans (le_max_right _ _) h_inter
        exact ⟨hcase.le, le_trans h1 (min_le_left _ _)⟩
      have hnotC : t - hD.hi ∉ C := fun h => hdisj (t - hD.hi) h hD.hi hD.hi_mem (by linarith)
      obtain ⟨n, hn⟩ := hC.cover_compl (t - hD.hi) hmemC hnotC
      have huR_lt : (hC.gaps n).2 < t - hD.lo := by
        by_contra hge
        push_neg at hge
        exact h_no_contain_D n ⟨hge, hn.1.le⟩
      have huR_mem : t - (hC.gaps n).2 ∈ Set.Icc hD.lo hD.hi := by
        have huR_gt : t - hD.hi < (hC.gaps n).2 := hn.2
        exact ⟨by linarith, by linarith⟩
      have huR_notD : t - (hC.gaps n).2 ∉ D :=
        fun h => hdisj (hC.gaps n).2 (hC.gap_endpoints n).2 (t - (hC.gaps n).2) h (by linarith)
      obtain ⟨m, hm⟩ := hD.cover_compl (t - (hC.gaps n).2) huR_mem huR_notD
      have hvL_ge : t - hD.hi ≤ t - (hD.gaps m).2 := by
        have := (hD.subset_hull (hD.gap_endpoints m).2).2
        linarith
      exact ⟨⟨true, n, m⟩, by dsimp [Cross, T1]; exact ⟨lt_of_lt_of_le hn.1 hvL_ge, by linarith [hm.2], by linarith [hm.1]⟩⟩
  -- Step function
  have hstep : ∀ s : Bool × ℕ × ℕ, Cross s →
      ∃ s' : Bool × ℕ × ℕ, Cross s' ∧
        ((s'.2.1 > s.2.1 ∧ s'.2.2 = s.2.2 ∧
          (∀ i ≤ s.2.1, hC.gaps s'.2.1 ≠ hC.gaps i)) ∨
         (s'.2.2 > s.2.2 ∧ s'.2.1 = s.2.1 ∧
          (∀ j ≤ s.2.2, hD.gaps s'.2.2 ≠ hD.gaps j))) := by
    rintro ⟨b, n, m⟩ hs
    cases b
    · -- T2 n m: vL < uL < vR < uR
      dsimp [Cross, T2] at hs
      rcases hs with ⟨hvL_uL, huL_vR, hvR_uR⟩
      let uL := (hC.gaps n).1
      let uR := (hC.gaps n).2
      let vL := t - (hD.gaps m).2
      let vR := t - (hD.gaps m).1
      have hU_pos : 0 < uR - uL := sub_pos.mpr (hC.gap_lt n)
      have hV_pos : 0 < vR - vL := by linarith [hD.gap_lt m]
      have hlU : ℓC * (uR - uL) ≤ hC.lBridge n := hC.lBridge_ge n
      have hlV : ℓD * ((hD.gaps m).2 - (hD.gaps m).1) ≤ hD.lBridge m := hD.lBridge_ge m
      have hprod_ge : (uR - uL) * (vR - vL) ≤ hC.lBridge n * hD.lBridge m := by
        have hlU_pos : 0 < ℓC * (uR - uL) := mul_pos hℓ_pos.1 hU_pos
        have hlV_pos : 0 < ℓD * (vR - vL) := mul_pos hℓ_pos.2 hV_pos
        have h1 : (ℓC * (uR - uL)) * (ℓD * (vR - vL)) ≤ hC.lBridge n * hD.lBridge m :=
          mul_le_mul hlU (by linarith [hlV]) hlV_pos.le (le_trans hlU_pos.le hlU)
        have h2 : (uR - uL) * (vR - vL) ≤ (ℓC * ℓD) * ((uR - uL) * (vR - vL)) :=
          le_mul_of_one_le_left (mul_pos hU_pos hV_pos).le hℓ
        linarith [show (ℓC * ℓD) * ((uR - uL) * (vR - vL)) = (ℓC * (uR - uL)) * (ℓD * (vR - vL)) by ring]
      have hor : uL - hC.lBridge n < vL ∨ uR < vR + hD.lBridge m := by
        by_contra hnot_or
        push_neg at hnot_or
        have h1 : hC.lBridge n < vR - vL := by linarith
        have h2 : hD.lBridge m < uR - uL := by linarith
        have h3 : hC.lBridge n * hD.lBridge m < (vR - vL) * (uR - uL) := by
          have hlU_nn : 0 ≤ hC.lBridge n := le_trans (mul_pos hℓ_pos.1 hU_pos).le hlU
          have hlV_nn : 0 ≤ hD.lBridge m := le_trans (mul_pos hℓ_pos.2 hV_pos).le (by linarith [hlV])
          exact mul_lt_mul'' h1 h2 hlU_nn hlV_nn
        linarith [show (vR - vL) * (uR - uL) = (uR - uL) * (vR - vL) by ring]
      rcases hor with hC_reach | hD_reach
      · have hvL_mem : vL ∈ Set.Icc hC.lo hC.hi :=
          ⟨le_trans (hC.lBridge_in_hull n) hC_reach.le,
           le_trans (lt_trans hvL_uL (lt_trans huL_vR hvR_uR)).le (hC.subset_hull (hC.gap_endpoints n).2).2⟩
        have hvL_notC : vL ∉ C :=
          fun h => hdisj vL h (hD.gaps m).2 (hD.gap_endpoints m).2 rfl
        obtain ⟨n', hn'⟩ := hC.cover_compl vL hvL_mem hvL_notC
        have hdisj_i : ∀ i ≤ n, hC.gaps n' ≠ hC.gaps i := by
          intro i hi heq
          have hvL_in_br : vL ∈ Set.Icc (uL - hC.lBridge n) uL := ⟨hC_reach.le, hvL_uL.le⟩
          have hvL_in_i : vL ∈ Set.Ioo (hC.gaps i).1 (hC.gaps i).2 := by rwa [← heq]
          exact Set.disjoint_left.mp (hC.lBridge_avoid_earlier n i hi) hvL_in_i hvL_in_br
        have hn'_gt : n < n' := by
          by_contra hle
          exact hdisj_i n' (not_lt.mp hle) rfl
        have huL_le : (hC.gaps n').2 ≤ uL := by
          by_contra hgt
          push_neg at hgt
          exact Set.disjoint_left.mp (hC.gap_disjoint n') ⟨lt_trans hn'.1 hvL_uL, hgt⟩ (hC.gap_endpoints n).1
        refine ⟨⟨true, n', m⟩, ?_, Or.inl ⟨hn'_gt, rfl, hdisj_i⟩⟩
        dsimp [Cross, T1]
        exact ⟨hn'.1, hn'.2, lt_of_le_of_lt huL_le huL_vR⟩
      · have huR_mem : t - uR ∈ Set.Icc hD.lo hD.hi := by
          have h1 : (hD.gaps m).1 - hD.lBridge m < t - uR := by linarith
          have h2 : t - uR < (hD.gaps m).1 := by linarith
          exact ⟨le_trans (hD.lBridge_in_hull m) h1.le, le_trans h2.le (hD.subset_hull (hD.gap_endpoints m).1).2⟩
        have huR_notD : t - uR ∉ D :=
          fun h => hdisj uR (hC.gap_endpoints n).2 (t - uR) h (by linarith)
        obtain ⟨m', hm'⟩ := hD.cover_compl (t - uR) huR_mem huR_notD
        have hdisj_j : ∀ j ≤ m, hD.gaps m' ≠ hD.gaps j := by
          intro j hj heq
          have h_in_br : t - uR ∈ Set.Icc ((hD.gaps m).1 - hD.lBridge m) (hD.gaps m).1 := by
            exact ⟨by linarith, by linarith⟩
          have h_in_j : t - uR ∈ Set.Ioo (hD.gaps j).1 (hD.gaps j).2 := by rwa [← heq]
          exact Set.disjoint_left.mp (hD.lBridge_avoid_earlier m j hj) h_in_j h_in_br
        have hm'_gt : m < m' := by
          by_contra hle
          exact hdisj_j m' (not_lt.mp hle) rfl
        have hdL_le : (hD.gaps m').2 ≤ (hD.gaps m).1 := by
          by_contra hgt
          push_neg at hgt
          have hlt1 : (hD.gaps m').1 < (hD.gaps m).1 := by linarith [hm'.1]
          exact Set.disjoint_left.mp (hD.gap_disjoint m') ⟨hlt1, hgt⟩ (hD.gap_endpoints m).1
        refine ⟨⟨true, n, m'⟩, ?_, Or.inr ⟨hm'_gt, rfl, hdisj_j⟩⟩
        dsimp [Cross, T1]
        exact ⟨by linarith [huL_vR, hdL_le], by linarith [hm'.2], by linarith [hm'.1]⟩
    · -- T1 n m: uL < vL < uR < vR
      dsimp [Cross, T1] at hs
      rcases hs with ⟨huL_vL, hvL_uR, huR_vR⟩
      let uL := (hC.gaps n).1
      let uR := (hC.gaps n).2
      let vL := t - (hD.gaps m).2
      let vR := t - (hD.gaps m).1
      have hU_pos : 0 < uR - uL := sub_pos.mpr (hC.gap_lt n)
      have hV_pos : 0 < vR - vL := by linarith [hD.gap_lt m]
      have hrU : rC * (uR - uL) ≤ hC.rBridge n := hC.rBridge_ge n
      have hrV : rD * ((hD.gaps m).2 - (hD.gaps m).1) ≤ hD.rBridge m := hD.rBridge_ge m
      have hprod_ge : (uR - uL) * (vR - vL) ≤ hC.rBridge n * hD.rBridge m := by
        have hrU_pos : 0 < rC * (uR - uL) := mul_pos hr_pos.1 hU_pos
        have hrV_pos : 0 < rD * (vR - vL) := mul_pos hr_pos.2 hV_pos
        have h1 : (rC * (uR - uL)) * (rD * (vR - vL)) ≤ hC.rBridge n * hD.rBridge m :=
          mul_le_mul hrU (by linarith [hrV]) hrV_pos.le (le_trans hrU_pos.le hrU)
        have h2 : (uR - uL) * (vR - vL) ≤ (rC * rD) * ((uR - uL) * (vR - vL)) :=
          le_mul_of_one_le_left (mul_pos hU_pos hV_pos).le hr
        linarith [show (rC * rD) * ((uR - uL) * (vR - vL)) = (rC * (uR - uL)) * (rD * (vR - vL)) by ring]
      have hor : vR < uR + hC.rBridge n ∨ vL - hD.rBridge m < uL := by
        by_contra hnot_or
        push_neg at hnot_or
        have h1 : hC.rBridge n < vR - vL := by linarith
        have h2 : hD.rBridge m < uR - uL := by linarith
        have h3 : hC.rBridge n * hD.rBridge m < (vR - vL) * (uR - uL) := by
          have hrU_nn : 0 ≤ hC.rBridge n := le_trans (mul_pos hr_pos.1 hU_pos).le hrU
          have hrV_nn : 0 ≤ hD.rBridge m := le_trans (mul_pos hr_pos.2 hV_pos).le (by linarith [hrV])
          exact mul_lt_mul'' h1 h2 hrU_nn hrV_nn
        linarith [show (vR - vL) * (uR - uL) = (uR - uL) * (vR - vL) by ring]
      rcases hor with hC_reach | hD_reach
      · have hvR_mem : vR ∈ Set.Icc hC.lo hC.hi :=
          ⟨le_trans (hC.subset_hull (hC.gap_endpoints n).1).1 (lt_trans huL_vL (lt_trans hvL_uR huR_vR)).le,
           le_trans hC_reach.le (hC.rBridge_in_hull n)⟩
        have hvR_notC : vR ∉ C :=
          fun h => hdisj vR h (hD.gaps m).1 (hD.gap_endpoints m).1 rfl
        obtain ⟨n', hn'⟩ := hC.cover_compl vR hvR_mem hvR_notC
        have hdisj_i : ∀ i ≤ n, hC.gaps n' ≠ hC.gaps i := by
          intro i hi heq
          have hvR_in_br : vR ∈ Set.Icc uR (uR + hC.rBridge n) := ⟨huR_vR.le, hC_reach.le⟩
          have hvR_in_i : vR ∈ Set.Ioo (hC.gaps i).1 (hC.gaps i).2 := by rwa [← heq]
          exact Set.disjoint_left.mp (hC.rBridge_avoid_earlier n i hi) hvR_in_i hvR_in_br
        have hn'_gt : n < n' := by
          by_contra hle
          exact hdisj_i n' (not_lt.mp hle) rfl
        have huR_le : uR ≤ (hC.gaps n').1 := by
          by_contra hlt
          push_neg at hlt
          exact Set.disjoint_left.mp (hC.gap_disjoint n') ⟨hlt, lt_trans huR_vR hn'.2⟩ (hC.gap_endpoints n).2
        refine ⟨⟨false, n', m⟩, ?_, Or.inl ⟨hn'_gt, rfl, hdisj_i⟩⟩
        dsimp [Cross, T2]
        exact ⟨lt_of_lt_of_le hvL_uR huR_le, hn'.1, hn'.2⟩
      · have huL_mem : t - uL ∈ Set.Icc hD.lo hD.hi := by
          have h1 : (hD.gaps m).2 < t - uL := by linarith
          have h2 : t - uL < (hD.gaps m).2 + hD.rBridge m := by linarith
          exact ⟨le_trans (hD.subset_hull (hD.gap_endpoints m).2).1 h1.le, le_trans h2.le (hD.rBridge_in_hull m)⟩
        have huL_notD : t - uL ∉ D :=
          fun h => hdisj uL (hC.gap_endpoints n).1 (t - uL) h (by linarith)
        obtain ⟨m', hm'⟩ := hD.cover_compl (t - uL) huL_mem huL_notD
        have hdisj_j : ∀ j ≤ m, hD.gaps m' ≠ hD.gaps j := by
          intro j hj heq
          have h_in_br : t - uL ∈ Set.Icc (hD.gaps m).2 ((hD.gaps m).2 + hD.rBridge m) := by
            exact ⟨by linarith, by linarith⟩
          have h_in_j : t - uL ∈ Set.Ioo (hD.gaps j).1 (hD.gaps j).2 := by rwa [← heq]
          exact Set.disjoint_left.mp (hD.rBridge_avoid_earlier m j hj) h_in_j h_in_br
        have hm'_gt : m < m' := by
          by_contra hle
          exact hdisj_j m' (not_lt.mp hle) rfl
        have hdR_le : (hD.gaps m).2 ≤ (hD.gaps m').1 := by
          by_contra hlt
          push_neg at hlt
          have hlt2 : (hD.gaps m).2 < (hD.gaps m').2 := by linarith [hm'.2]
          exact Set.disjoint_left.mp (hD.gap_disjoint m') ⟨hlt, hlt2⟩ (hD.gap_endpoints m).2
        refine ⟨⟨false, n, m'⟩, ?_, Or.inr ⟨hm'_gt, rfl, hdisj_j⟩⟩
        dsimp [Cross, T2]
        exact ⟨by linarith [hm'.2], by linarith [hm'.1], lt_of_le_of_lt (by linarith) hvL_uR⟩
  -- Build infinite chain
  obtain ⟨s₀, hs₀⟩ := hinit
  let stepFn : { s : Bool × ℕ × ℕ // Cross s } → { s : Bool × ℕ × ℕ // Cross s } :=
    fun s => ⟨Classical.choose (hstep s.1 s.2), (Classical.choose_spec (hstep s.1 s.2)).1⟩
  let chain : ℕ → { s : Bool × ℕ × ℕ // Cross s } := Nat.rec ⟨s₀, hs₀⟩ (fun _ prev => stepFn prev)
  let Nseq : ℕ → ℕ := fun i => (chain i).1.2.1
  let Mseq : ℕ → ℕ := fun i => (chain i).1.2.2
  have hchain_step : ∀ i,
      (Nseq (i + 1) > Nseq i ∧ Mseq (i + 1) = Mseq i ∧ ∀ j ≤ Nseq i, hC.gaps (Nseq (i + 1)) ≠ hC.gaps j) ∨
      (Mseq (i + 1) > Mseq i ∧ Nseq (i + 1) = Nseq i ∧ ∀ j ≤ Mseq i, hD.gaps (Mseq (i + 1)) ≠ hD.gaps j) :=
    fun i => (Classical.choose_spec (hstep (chain i).1 (chain i).2)).2
  have hN_mono : Monotone Nseq := monotone_nat_of_le_succ fun i => by
    rcases hchain_step i with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact h.le
    · exact h.ge
  have hM_mono : Monotone Mseq := monotone_nat_of_le_succ fun i => by
    rcases hchain_step i with ⟨_, h, _⟩ | ⟨h, _⟩
    · exact h.ge
    · exact h.le
  have hC_width : ∀ i, 2 * δ ≤ (hC.gaps (Nseq i)).2 - (hC.gaps (Nseq i)).1 := by
    intro i
    have hcr := (chain i).2
    dsimp [Cross] at hcr
    cases hb : (chain i).1.1
    · rw [hb] at hcr
      dsimp [T2] at hcr
      have h1 := hdist_ge (hC.gaps (Nseq i)).1 (hC.gap_endpoints _).1 (hD.gaps (Mseq i)).1 (hD.gap_endpoints _).1
      have h2 := hdist_ge (hC.gaps (Nseq i)).2 (hC.gap_endpoints _).2 (hD.gaps (Mseq i)).1 (hD.gap_endpoints _).1
      rw [abs_of_neg (by linarith [hcr.2.1])] at h1
      rw [abs_of_pos (by linarith [hcr.2.2])] at h2
      linarith
    · rw [hb] at hcr
      dsimp [T1] at hcr
      have h1 := hdist_ge (hC.gaps (Nseq i)).1 (hC.gap_endpoints _).1 (hD.gaps (Mseq i)).2 (hD.gap_endpoints _).2
      have h2 := hdist_ge (hC.gaps (Nseq i)).2 (hC.gap_endpoints _).2 (hD.gaps (Mseq i)).2 (hD.gap_endpoints _).2
      rw [abs_of_neg (by linarith [hcr.1])] at h1
      rw [abs_of_pos (by linarith [hcr.2.1])] at h2
      linarith
  have hD_width : ∀ i, 2 * δ ≤ (hD.gaps (Mseq i)).2 - (hD.gaps (Mseq i)).1 := by
    intro i
    have hcr := (chain i).2
    dsimp [Cross] at hcr
    cases hb : (chain i).1.1
    · rw [hb] at hcr
      dsimp [T2] at hcr
      have h1 := hdist_ge (hC.gaps (Nseq i)).1 (hC.gap_endpoints _).1 (hD.gaps (Mseq i)).2 (hD.gap_endpoints _).2
      have h2 := hdist_ge (hC.gaps (Nseq i)).1 (hC.gap_endpoints _).1 (hD.gaps (Mseq i)).1 (hD.gap_endpoints _).1
      rw [abs_of_pos (by linarith [hcr.1])] at h1
      rw [abs_of_neg (by linarith [hcr.2.1])] at h2
      linarith
    · rw [hb] at hcr
      dsimp [T1] at hcr
      have h1 := hdist_ge (hC.gaps (Nseq i)).2 (hC.gap_endpoints _).2 (hD.gaps (Mseq i)).2 (hD.gap_endpoints _).2
      have h2 := hdist_ge (hC.gaps (Nseq i)).2 (hC.gap_endpoints _).2 (hD.gaps (Mseq i)).1 (hD.gap_endpoints _).1
      rw [abs_of_pos (by linarith [hcr.2.1])] at h1
      rw [abs_of_neg (by linarith [hcr.2.2])] at h2
      linarith
  -- Either Nseq jumps infinitely often or Mseq jumps infinitely often
  let JC : Set ℕ := { i | Nseq (i + 1) > Nseq i }
  let JD : Set ℕ := { i | Mseq (i + 1) > Mseq i }
  have huniv : JC ∪ JD = Set.univ := by
    ext i
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, JC, JD]
    rcases hchain_step i with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hinf : JC.Infinite ∨ JD.Infinite := by
    by_contra hfin
    push_neg at hfin
    have : (JC ∪ JD).Finite := hfin.1.union hfin.2
    rw [huniv] at this
    exact Set.infinite_univ this
  rcases hinf with hJC | hJD
  · obtain ⟨K, hK⟩ := exists_nat_gt ((hC.hi - hC.lo) / (2 * δ))
    have hK_lt : hC.hi - hC.lo < (K : ℝ) * (2 * δ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hK
      linarith
    let f : ℕ → ℕ := Nat.rec (hJC.nonempty.some) (fun _ prev => (hJC.exists_gt prev).choose)
    have hf_mem : ∀ r, f r ∈ JC := fun r => by
      induction r with
      | zero => exact hJC.nonempty.some_mem
      | succ r _ => exact (hJC.exists_gt (f r)).choose_spec.1
    have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun r => (hJC.exists_gt (f r)).choose_spec.2
    have hdisj_f : Set.Pairwise (↑(Finset.range K) : Set ℕ)
        (fun r₁ r₂ => Disjoint (Set.Ioo (hC.gaps (Nseq (f r₁ + 1))).1 (hC.gaps (Nseq (f r₁ + 1))).2)
                               (Set.Ioo (hC.gaps (Nseq (f r₂ + 1))).1 (hC.gaps (Nseq (f r₂ + 1))).2)) := by
      have hne_lt : ∀ a b, a < b → hC.gaps (Nseq (f a + 1)) ≠ hC.gaps (Nseq (f b + 1)) := by
        intro a b hlt
        rcases hchain_step (f b) with ⟨_, _, havoid⟩ | ⟨_, hNeq, _⟩
        · exact (havoid _ (hN_mono (Nat.succ_le_of_lt (hf_strict hlt)))).symm
        · have hmem := hf_mem b
          dsimp [JC] at hmem
          linarith
      intro r₁ _ r₂ _ hne
      apply gap_disjoint_of_ne hC
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact hne_lt r₁ r₂ hlt
      · exact absurd rfl hne
      · exact (hne_lt r₂ r₁ hgt).symm
    have hvol : ∑ r ∈ Finset.range K, ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal (hC.hi - hC.lo) := by
      calc ∑ r ∈ Finset.range K, ENNReal.ofReal (2 * δ)
          ≤ ∑ r ∈ Finset.range K, MeasureTheory.volume (Set.Ioo (hC.gaps (Nseq (f r + 1))).1 (hC.gaps (Nseq (f r + 1))).2) := by
            apply Finset.sum_le_sum
            intro r _
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (hC_width (f r + 1))
        _ = MeasureTheory.volume (⋃ r ∈ Finset.range K, Set.Ioo (hC.gaps (Nseq (f r + 1))).1 (hC.gaps (Nseq (f r + 1))).2) := by
            symm
            exact MeasureTheory.measure_biUnion_finset hdisj_f (fun _ _ => measurableSet_Ioo)
        _ ≤ MeasureTheory.volume (Set.Icc hC.lo hC.hi) := by
            apply MeasureTheory.measure_mono
            intro x hx
            simp only [Set.mem_iUnion] at hx
            rcases hx with ⟨r, _, hr⟩
            exact gap_subset_hull hC _ hr
        _ = ENNReal.ofReal (hC.hi - hC.lo) := Real.volume_Icc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg K)] at hvol
    have hle := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hC.hull_le)).mp hvol
    linarith
  · obtain ⟨K, hK⟩ := exists_nat_gt ((hD.hi - hD.lo) / (2 * δ))
    have hK_lt : hD.hi - hD.lo < (K : ℝ) * (2 * δ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hK
      linarith
    let f : ℕ → ℕ := Nat.rec (hJD.nonempty.some) (fun _ prev => (hJD.exists_gt prev).choose)
    have hf_mem : ∀ r, f r ∈ JD := fun r => by
      induction r with
      | zero => exact hJD.nonempty.some_mem
      | succ r _ => exact (hJD.exists_gt (f r)).choose_spec.1
    have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun r => (hJD.exists_gt (f r)).choose_spec.2
    have hdisj_f : Set.Pairwise (↑(Finset.range K) : Set ℕ)
        (fun r₁ r₂ => Disjoint (Set.Ioo (hD.gaps (Mseq (f r₁ + 1))).1 (hD.gaps (Mseq (f r₁ + 1))).2)
                               (Set.Ioo (hD.gaps (Mseq (f r₂ + 1))).1 (hD.gaps (Mseq (f r₂ + 1))).2)) := by
      have hne_lt : ∀ a b, a < b → hD.gaps (Mseq (f a + 1)) ≠ hD.gaps (Mseq (f b + 1)) := by
        intro a b hlt
        rcases hchain_step (f b) with ⟨_, hMeq, _⟩ | ⟨_, _, havoid⟩
        · have hmem := hf_mem b
          dsimp [JD] at hmem
          linarith
        · exact (havoid _ (hM_mono (Nat.succ_le_of_lt (hf_strict hlt)))).symm
      intro r₁ _ r₂ _ hne
      apply gap_disjoint_of_ne hD
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact hne_lt r₁ r₂ hlt
      · exact absurd rfl hne
      · exact (hne_lt r₂ r₁ hgt).symm
    have hvol : ∑ r ∈ Finset.range K, ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal (hD.hi - hD.lo) := by
      calc ∑ r ∈ Finset.range K, ENNReal.ofReal (2 * δ)
          ≤ ∑ r ∈ Finset.range K, MeasureTheory.volume (Set.Ioo (hD.gaps (Mseq (f r + 1))).1 (hD.gaps (Mseq (f r + 1))).2) := by
            apply Finset.sum_le_sum
            intro r _
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_le_ofReal (hD_width (f r + 1))
        _ = MeasureTheory.volume (⋃ r ∈ Finset.range K, Set.Ioo (hD.gaps (Mseq (f r + 1))).1 (hD.gaps (Mseq (f r + 1))).2) := by
            symm
            exact MeasureTheory.measure_biUnion_finset hdisj_f (fun _ _ => measurableSet_Ioo)
        _ ≤ MeasureTheory.volume (Set.Icc hD.lo hD.hi) := by
            apply MeasureTheory.measure_mono
            intro x hx
            simp only [Set.mem_iUnion] at hx
            rcases hx with ⟨r, _, hr⟩
            exact gap_subset_hull hD _ hr
        _ = ENNReal.ofReal (hD.hi - hD.lo) := Real.volume_Icc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg K)] at hvol
    have hle := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hD.hull_le)).mp hvol
    linarith
