-- Prove2me | solution 1 for MinSumFPT.Gonz.gonzalez_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:23:21.851229+00:00
-- url     : https://prove2.me/submissions/7d1eb9b8-ed6d-4dbd-9166-76a709f5a717

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_9d.hex_55.Def_MinSumFPT_wSum
import Definitions.hex_e3.hex_d9.Def_MinSumFPT_Gonz


namespace MinSumFPT.Gonz

open Finset

variable {n : ℕ} (d : Fin n → Fin n → ℝ)


lemma md_le (c : ℕ → Fin n) {t s : ℕ} (hs : s ≤ t) (p : Fin n) : md d c t p ≤ d p (c s) :=
  inf'_le _ (by simp; omega)

lemma md_anti (c : ℕ → Fin n) {t t' : ℕ} (h : t ≤ t') (p : Fin n) : md d c t' p ≤ md d c t p := by
  unfold md
  apply le_inf'
  intro s hs
  exact inf'_le _ (by simp at hs ⊢; omega)

lemma md_nonneg (hd : MinSumClust.IsPseudometric d) (c : ℕ → Fin n) (t : ℕ) (p : Fin n) :
    0 ≤ md d c t p := by
  unfold md; exact le_inf' _ _ (fun s _ => hd.2.1 _ _)

lemma exists_md_eq (c : ℕ → Fin n) (t : ℕ) (p : Fin n) : ∃ s ≤ t, md d c t p = d p (c s) := by
  obtain ⟨s, hs, h⟩ := exists_mem_eq_inf' (s := range (t+1)) ⟨0, by simp⟩ (fun s => d p (c s))
  exact ⟨s, by simp at hs; omega, h⟩



lemma md_le_rad (c : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) (hff : FF d c k) (p : Fin n) :
    md d c (k-1) p ≤ rad d c k := by
  have := hff (k-1) (by omega) p
  rwa [show k - 1 + 1 = k by omega] at this

lemma rad_le_dist (c : ℕ → Fin n) {k : ℕ} (hff : FF d c k) {s t : ℕ} (hst : s < t) (htk : t ≤ k) :
    rad d c k ≤ d (c t) (c s) := by
  unfold rad
  have h1 : md d c (t-1) (c t) ≤ d (c t) (c s) := md_le d c (by omega) _
  have h2 : md d c (t-1) (c k) ≤ md d c (t-1) (c t) := by
    have := hff (t-1) (by omega) (c k)
    rwa [show t - 1 + 1 = t by omega] at this
  have h3 : md d c (k-1) (c k) ≤ md d c (t-1) (c k) := md_anti d c (by omega) _
  linarith

lemma rad_nonneg (hd : MinSumClust.IsPseudometric d) (c : ℕ → Fin n) (k : ℕ) : 0 ≤ rad d c k :=
  md_nonneg d hd c _ _

lemma cost_nonneg (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) :
    0 ≤ MinSumClust.cost d C := by
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hd.2.1 _ _))

lemma cost_mono (hd : MinSumClust.IsPseudometric d) {C D : Finset (Fin n)} (h : C ⊆ D) :
    MinSumClust.cost d C ≤ MinSumClust.cost d D := by
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  calc ∑ i ∈ C, ∑ j ∈ C, d i j ≤ ∑ i ∈ C, ∑ j ∈ D, d i j :=
        sum_le_sum (fun i _ => sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hd.2.1 _ _))
    _ ≤ ∑ i ∈ D, ∑ j ∈ D, d i j :=
        sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sum_nonneg (fun _ _ => hd.2.1 _ _))

lemma labCost_nonneg (hd : MinSumClust.IsPseudometric d) {k : ℕ} (σ : Fin n → Fin k) :
    0 ≤ labCost d σ := sum_nonneg (fun _ _ => cost_nonneg d hd _)

lemma cost_ge_pair (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : d x y + d y x ≤ MinSumClust.cost d C := by
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  have hsub : ({x, y} : Finset (Fin n)) ⊆ C := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  calc d x y + d y x = ∑ i ∈ ({x, y} : Finset (Fin n)), ∑ j ∈ ({x, y} : Finset (Fin n)), d i j := by
        rw [sum_pair hxy, sum_pair hxy, sum_pair hxy, hd.1 x, hd.1 y]; ring
    _ ≤ _ := by
        have := cost_mono d hd hsub
        unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1 at this
        exact this

lemma cluster_cost_le_labCost (hd : MinSumClust.IsPseudometric d) {k : ℕ} (σ : Fin n → Fin k)
    (i : Fin k) : MinSumClust.cost d (clusterOf σ i) ≤ labCost d σ :=
  single_le_sum (f := fun i => MinSumClust.cost d (clusterOf σ i)) (fun _ _ => cost_nonneg d hd _)
    (mem_univ i)

/-- (G3) every labelling into `k` labels costs at least `2r`. -/
theorem two_rad_le_labCost (hd : MinSumClust.IsPseudometric d) (c : ℕ → Fin n) {k : ℕ}
    (hff : FF d c k) (σ : Fin n → Fin k) : 2 * rad d c k ≤ labCost d σ := by
  -- pigeonhole on s ↦ σ (c s), s ∈ Fin (k+1)
  have hni : ¬ Function.Injective (fun s : Fin (k+1) => σ (c s)) := by
    intro h; have := Fintype.card_le_of_injective _ h; simp at this
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨a, b, hab, hne⟩ := hni
  rcases lt_or_gt_of_ne (show (a : ℕ) ≠ b from fun h => hne (Fin.ext h)) with h | h
  · have hr := rad_le_dist d c hff h (by omega)
    by_cases hp : c b = c a
    · rw [hp, hd.1] at hr; linarith [labCost_nonneg d hd σ]
    · have := cost_ge_pair d hd (clusterOf σ (σ (c a))) (x := c b) (y := c a)
        (by simp [clusterOf]; exact hab.symm) (by simp [clusterOf]) hp
      have h2 := cluster_cost_le_labCost d hd σ (σ (c a))
      rw [hd.2.2.1 (c a) (c b)] at this
      linarith
  · have hr := rad_le_dist d c hff h (by omega)
    by_cases hp : c a = c b
    · rw [hp, hd.1] at hr; linarith [labCost_nonneg d hd σ]
    · have := cost_ge_pair d hd (clusterOf σ (σ (c a))) (x := c a) (y := c b)
        (by simp [clusterOf]) (by simp [clusterOf]; exact hab.symm) hp
      have h2 := cluster_cost_le_labCost d hd σ (σ (c a))
      rw [hd.2.2.1 (c b) (c a)] at this
      linarith



lemma distToSet_cset (c : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) (p : Fin n) :
    distToSet d (cset c k) (cset_nonempty c hk) p = md d c (k-1) p := by
  unfold distToSet cset md
  apply le_antisymm
  · apply le_inf'; intro s hs
    exact inf'_le _ (mem_image.2 ⟨s, by simp at hs ⊢; omega, rfl⟩)
  · apply le_inf'; intro q hq
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hq
    exact inf'_le _ (by simp at hs ⊢; omega)

/-- (G4) `∑_p d(p, M₀) ≤ n r`. -/
theorem sum_distToSet_le (c : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) (hff : FF d c k) :
    ∑ p, distToSet d (cset c k) (cset_nonempty c hk) p ≤ n * rad d c k := by
  calc ∑ p, distToSet d (cset c k) (cset_nonempty c hk) p ≤ ∑ _p : Fin n, rad d c k := by
        apply sum_le_sum; intro p _; rw [distToSet_cset d c hk]; exact md_le_rad d c hk hff p
    _ = n * rad d c k := by simp

/-- (G5) a nearest-center labelling costs at most `2 n ∑_p d(p,M₀)`. -/
theorem labCost_nearest_le (hd : MinSumClust.IsPseudometric d) (c : ℕ → Fin n) {k : ℕ}
    (σ : Fin n → Fin k) (hσ : ∀ p, d p (c (σ p)) = md d c (k-1) p) :
    labCost d σ ≤ 2 * n * ∑ p, md d c (k-1) p := by
  unfold labCost
  have hcl : ∀ i : Fin k, MinSumClust.cost d (clusterOf σ i) ≤
      2 * n * ∑ p ∈ clusterOf σ i, md d c (k-1) p := by
    intro i
    unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
    have hpt : ∀ x ∈ clusterOf σ i, d x (c i) = md d c (k-1) x := by
      intro x hx; simp [clusterOf] at hx; rw [← hσ x, hx]
    calc ∑ x ∈ clusterOf σ i, ∑ y ∈ clusterOf σ i, d x y
        ≤ ∑ x ∈ clusterOf σ i, ∑ y ∈ clusterOf σ i, (md d c (k-1) x + md d c (k-1) y) := by
          apply sum_le_sum; intro x hx; apply sum_le_sum; intro y hy
          have := hd.2.2.2 x (c i) y
          rw [hd.2.2.1 (c i) y, hpt x hx, hpt y hy] at this; exact this
      _ = 2 * (clusterOf σ i).card * ∑ p ∈ clusterOf σ i, md d c (k-1) p := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
          rw [← mul_sum]; ring
      _ ≤ 2 * n * ∑ p ∈ clusterOf σ i, md d c (k-1) p := by
          have hs : 0 ≤ ∑ p ∈ clusterOf σ i, md d c (k-1) p :=
            sum_nonneg (fun _ _ => md_nonneg d hd c _ _)
          have hc : ((clusterOf σ i).card : ℝ) ≤ n := by
            have := card_le_univ (clusterOf σ i); simp at this; exact_mod_cast this
          nlinarith
  calc ∑ i, MinSumClust.cost d (clusterOf σ i) ≤ ∑ i, 2 * n * ∑ p ∈ clusterOf σ i, md d c (k-1) p :=
        sum_le_sum (fun i _ => hcl i)
    _ = 2 * n * ∑ p, md d c (k-1) p := by
        rw [← mul_sum]; congr 1
        rw [← sum_fiberwise_of_maps_to (g := σ) (s := univ) (t := univ) (fun _ _ => mem_univ _)]
        rfl

lemma exists_nearest (c : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k) :
    ∃ σ : Fin n → Fin k, ∀ p, d p (c (σ p)) = md d c (k-1) p := by
  choose s hs heq using fun p => exists_md_eq d c (k-1) p
  exact ⟨fun p => ⟨s p, by have := hs p; omega⟩, fun p => (heq p).symm⟩

lemma optCost_le (hd : MinSumClust.IsPseudometric d) {k : ℕ} (σ : Fin n → Fin k) :
    optCost d k ≤ labCost d σ :=
  ciInf_le ⟨0, by rintro _ ⟨τ, rfl⟩; exact labCost_nonneg d hd τ⟩ σ

/-- (G5') `OPT ≤ 2 n² r`. -/
theorem optCost_le_rad (hd : MinSumClust.IsPseudometric d) (c : ℕ → Fin n) {k : ℕ} (hk : 1 ≤ k)
    (hff : FF d c k) : optCost d k ≤ 2 * (n : ℝ) ^ 2 * rad d c k := by
  obtain ⟨σ, hσ⟩ := exists_nearest d c hk
  have h1 := labCost_nearest_le d hd c σ hσ
  have h2 : ∑ p, md d c (k-1) p ≤ n * rad d c k := by
    calc ∑ p, md d c (k-1) p ≤ ∑ _p : Fin n, rad d c k :=
          sum_le_sum (fun p _ => md_le_rad d c hk hff p)
      _ = n * rad d c k := by simp
  have := optCost_le d hd σ
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-! ## surjectify -/

lemma labCost_update_le (hd : MinSumClust.IsPseudometric d) {k : ℕ} (σ : Fin n → Fin k)
    (x : Fin n) (j : Fin k) (hj : clusterOf σ j = ∅) :
    labCost d (Function.update σ x j) ≤ labCost d σ := by
  unfold labCost
  have hne : σ x ≠ j := by
    intro h; have : x ∈ clusterOf σ j := by simp [clusterOf, h]
    rw [hj] at this; simp at this
  have hcl : ∀ i, clusterOf (Function.update σ x j) i =
      if i = j then {x} else (clusterOf σ i).erase x := by
    intro i; ext y
    simp only [clusterOf, mem_filter, mem_univ, true_and]
    by_cases hi : i = j
    · subst hi; simp only [if_true, mem_singleton]
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
        intro h; have : y ∈ clusterOf σ i := by simp [clusterOf, h]
        rw [hj] at this; simp at this
    · simp only [hi, if_false, mem_erase, mem_filter, mem_univ, true_and]
      by_cases hy : y = x
      · subst hy; simp [Ne.symm hi]
      · simp [hy]
  apply sum_le_sum; intro i _
  rw [hcl i]
  split_ifs with hi
  · subst hi; rw [hj]
    unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1; simp [hd.1]
  · exact cost_mono d hd (erase_subset _ _)

lemma exists_big_cluster {k : ℕ} (σ : Fin n → Fin k) (hkn : k ≤ n)
    (hns : ¬ Function.Surjective σ) : ∃ x, 2 ≤ (clusterOf σ (σ x)).card := by
  by_contra h
  push Not at h
  have hinj : Function.Injective σ := by
    intro a b hab
    by_contra hne
    have : 2 ≤ (clusterOf σ (σ a)).card := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ clusterOf σ (σ a) := by
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp [clusterOf, hab]
      calc 2 = ({a, b} : Finset (Fin n)).card := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    have := h a; omega
  have hc := Fintype.card_le_of_injective σ hinj
  simp at hc
  have := (Fintype.bijective_iff_injective_and_card σ).2 ⟨hinj, by simp; omega⟩
  exact hns this.2

end MinSumFPT.Gonz


open MinSumFPT MinSumFPT.Gonz in
theorem solution {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (c : ℕ → Fin n) (hk : 1 ≤ k) (hff : FF d c k) :
    0 ≤ rad d c k ∧ (∀ σ : Fin n → Fin k, 2 * rad d c k ≤ labCost d σ) ∧
    ∑ p, distToSet d (cset c k) (cset_nonempty c hk) p ≤ n * rad d c k ∧
    optCost d k ≤ 2 * (n : ℝ) ^ 2 * rad d c k ∧
    (∀ σ : Fin n → Fin k, (∀ p, d p (c (σ p)) = md d c (k-1) p) →
      labCost d σ ≤ 2 * n * ∑ p, md d c (k-1) p) :=
  ⟨rad_nonneg d hd c k, two_rad_le_labCost d hd c hff, sum_distToSet_le d c hk hff,
    optCost_le_rad d hd c hk hff, fun σ hσ => labCost_nearest_le d hd c σ hσ⟩

