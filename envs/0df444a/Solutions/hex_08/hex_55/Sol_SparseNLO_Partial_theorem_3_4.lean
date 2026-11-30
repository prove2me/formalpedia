-- Prove2me | solution 1 for SparseNLO.Partial.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T11:04:39.276511+00:00
-- url     : https://prove2.me/submissions/e8fa7f39-ce97-4d28-9af5-963527f371fc

import Mathlib
import Definitions.hex_cd.hex_94.Def_SparseNLO_Partial_Method
import Theorems.hex_4a.hex_18.Thm_SparseNLO_Partial_lemma_2_2
import Theorems.hex_01.hex_49.Thm_SparseNLO_Partial_lemma_2_6
import Theorems.hex_fc.hex_19.Thm_SparseNLO_Partial_lemma_4_1

open Filter Topology
open scoped RealInnerProductSpace

namespace SparseNLO.Partial

/-- A cluster point inequality: a bound `φ ≤ δₖ + ψ` along the sequence, with `δₖ → 0`,
passes to the cluster point. -/
lemma cluster_le {E : Type*} [TopologicalSpace E] {u : ℕ → E} {xs : E}
    (hacc : MapClusterPt xs atTop u) {φ ψ : E → ℝ} (hφ : ContinuousAt φ xs)
    (hψ : ContinuousAt ψ xs) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {U : Set E}
    (hU : U ∈ 𝓝 xs) (h : ∀ k, u k ∈ U → φ (u k) ≤ δ k + ψ (u k)) : φ xs ≤ ψ xs := by
  by_contra hlt
  push Not at hlt
  set a := φ xs - ψ xs with ha
  have ha0 : 0 < a / 2 := by linarith
  have h1 : ∀ᶠ y in 𝓝 xs, a / 2 < φ y - ψ y :=
    (hφ.sub hψ).eventually (lt_mem_nhds (by simp only [Pi.sub_apply]; linarith))
  have h2 : ∀ᶠ k in atTop, δ k < a / 2 := hδ.eventually (gt_mem_nhds ha0)
  have h3 := mapClusterPt_iff_frequently.mp hacc _ (Filter.inter_mem hU h1)
  obtain ⟨k, ⟨hkU, hk1⟩, hk2⟩ := (h3.and_eventually h2).exists
  have := h k hkU
  simp only [Set.mem_ofPred_eq] at hk1
  linarith

lemma mem_I1 {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} : i ∈ I1 x ↔ x i ≠ 0 := by
  simp [I1]

lemma mem_I0 {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} : i ∈ I0 x ↔ x i = 0 := by
  simp [I0]

lemma card_I1 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : (I1 x).card = l0 x := rfl

lemma sq_le_maxSq {n : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    (v : EuclideanSpace ℝ (Fin n)) : (v i) ^ 2 ≤ maxSq S v := by
  unfold maxSq
  have h : ‖v i‖₊ ^ 2 ≤ S.sup fun i => ‖v i‖₊ ^ 2 :=
    Finset.le_sup (f := fun i => ‖v i‖₊ ^ 2) hi
  have h2 : ((‖v i‖₊ ^ 2 : NNReal) : ℝ) ≤ ((S.sup fun i => ‖v i‖₊ ^ 2 : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr h
  simpa [sq_abs] using h2

lemma maxSq_nonneg {n : ℕ} (S : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maxSq S v := NNReal.coe_nonneg _

lemma le_of_half {L2 M d : ℝ} (hL : 0 < L2) (h : 1 / (2 * L2) * M ≤ d) : M ≤ 2 * L2 * d := by
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h
  linarith

lemma Ms_nonneg {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ Ms s x := by
  unfold Ms
  rw [List.getD_eq_getElem?_getD]
  rcases h : ((Finset.univ.val.map (fun i => |x i|)).sort (fun a b : ℝ => b ≤ a))[s - 1]? with
    _ | a
  · simp
  · have ha := List.mem_of_getElem? h
    rw [Multiset.mem_sort, Multiset.mem_map] at ha
    obtain ⟨i, _, rfl⟩ := ha
    simp

/-- When `‖x‖₀ = s`, `M_s(x)` is the absolute value of a nonzero entry of `x`. -/
lemma Ms_exists {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hl : l0 x = s) : ∃ j, x j ≠ 0 ∧ Ms s x = |x j| := by
  set L := (Finset.univ.val.map (fun i => |x i|)).sort (fun a b : ℝ => b ≤ a) with hL
  have hlen : L.length = n := by simp [L]
  have hidx : s - 1 < L.length := by omega
  have hMs : Ms s x = L[s - 1] := by
    show L.getD (s - 1) 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  have hmem : L[s - 1] ∈ L := List.getElem_mem hidx
  have hmem' := Multiset.mem_map.mp ((Multiset.mem_sort (fun a b : ℝ => b ≤ a)).mp hmem)
  obtain ⟨j, _, hj⟩ := hmem'
  refine ⟨j, ?_, by rw [hMs, hj]⟩
  intro hxj
  have ha0 : L[s - 1] ≤ 0 := by rw [← hj, hxj]; simp
  have hsorted : L.Pairwise (fun a b : ℝ => b ≤ a) := Multiset.pairwise_sort _ _
  have hcount : L.countP (fun b => decide (0 < b)) = s := by
    rw [← Multiset.coe_countP, hL, Multiset.sort_eq, Multiset.countP_map, ← hl]
    simp [l0, Finset.card, Finset.filter_val, abs_pos]
  have hdrop : (L.drop (s - 1)).countP (fun b => decide (0 < b)) = 0 := by
    rw [List.countP_eq_zero]
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [List.getElem_drop]
    simp only [decide_eq_true_eq, not_lt]
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · subst h0; simpa using ha0
    · have := List.pairwise_iff_getElem.mp hsorted (s - 1) (s - 1 + q) hidx
        (by rw [List.length_drop] at hq; omega) (by omega)
      linarith
  have htake : (L.take (s - 1)).countP (fun b => decide (0 < b)) ≤ s - 1 :=
    (List.countP_le_length).trans (by simp)
  have := List.countP_append (l₁ := L.take (s - 1)) (l₂ := L.drop (s - 1))
    (p := fun b => decide (0 < b))
  rw [List.take_append_drop, hcount, hdrop] at this
  omega

lemma l0_add_single_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    l0 (x + EuclideanSpace.single i t) ≤ l0 x + 1 := by
  have hsub : I1 (x + EuclideanSpace.single i t) ⊆ insert i (I1 x) := by
    intro j hj
    rw [mem_I1] at hj
    rw [Finset.mem_insert, mem_I1]
    by_cases h : j = i
    · exact Or.inl h
    · right; simpa [h] using hj
  calc l0 (x + EuclideanSpace.single i t) = (I1 (x + EuclideanSpace.single i t)).card := rfl
    _ ≤ (insert i (I1 x)).card := Finset.card_le_card hsub
    _ ≤ (I1 x).card + 1 := Finset.card_insert_le _ _

lemma l0_add_single_of_mem {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : i ∈ I1 x)
    (t : ℝ) : l0 (x + EuclideanSpace.single i t) ≤ l0 x := by
  have hsub : I1 (x + EuclideanSpace.single i t) ⊆ I1 x := by
    intro j hj
    by_cases h : j = i
    · rw [h]; exact hi
    · rw [mem_I1] at hj ⊢; simpa [h] using hj
  exact Finset.card_le_card hsub

lemma l0_swap_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {m i2 : Fin n} (hm : m ∈ I1 x)
    (hne : i2 ≠ m) (t : ℝ) :
    l0 (x - EuclideanSpace.single m (x m) + EuclideanSpace.single i2 t) ≤ l0 x := by
  have hsub : I1 (x - EuclideanSpace.single m (x m) + EuclideanSpace.single i2 t) ⊆
      insert i2 ((I1 x).erase m) := by
    intro j hj
    rw [mem_I1] at hj
    rw [Finset.mem_insert, Finset.mem_erase, mem_I1]
    by_cases h : j = i2
    · exact Or.inl h
    · right
      by_cases hjm : j = m
      · subst hjm; simp [h] at hj
      · exact ⟨hjm, by simpa [h, hjm] using hj⟩
  have hc : ((I1 x).erase m).card + 1 = (I1 x).card := Finset.card_erase_add_one hm
  calc l0 _ = (I1 (x - EuclideanSpace.single m (x m) + EuclideanSpace.single i2 t)).card := rfl
    _ ≤ (insert i2 ((I1 x).erase m)).card := Finset.card_le_card hsub
    _ ≤ ((I1 x).erase m).card + 1 := Finset.card_insert_le _ _
    _ = l0 x := hc

theorem main {n s : ℕ} (hs : 0 < s) (hsn : s < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f) (hbdd : ∃ γ : ℝ, ∀ x, γ ≤ f x)
    (Lf : NNReal) (hLf : LipschitzWith Lf (gradient f))
    (L2 : ℝ) (hL2pos : 0 < L2) (hL2 : LocalLipschitz f L2)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (hrun : IsPartialRun f s x)
    (xstar : EuclideanSpace ℝ (Fin n)) (hacc : MapClusterPt xstar atTop x) :
    IsLStationary f s L2 xstar := by
  have hg : Continuous (gradient f) := hLf.continuous
  -- every iterate stays in `C_s`
  have hle : ∀ k, l0 (x k) ≤ s := by
    intro k
    induction k with
    | zero => exact hrun.1
    | succ k ih =>
      rcases ih.lt_or_eq with h | h
      · rcases (hrun.2 k).1 h with ⟨i, t, heq, _, _⟩ | ⟨_, heq⟩
        · rw [heq]; have := l0_add_single_le (x k) i t; omega
        · rw [heq]; exact ih
      · obtain ⟨i1, T1, i2, m, T2, hi1, _, hi2, _, hm, _, _, hlt, hnlt⟩ := (hrun.2 k).2 h
        by_cases hc : f (x k + EuclideanSpace.single i1 T1) <
            f (x k - EuclideanSpace.single m (x k m) + EuclideanSpace.single i2 T2)
        · rw [hlt hc]; exact (l0_add_single_of_mem _ hi1 _).trans ih
        · have hne : i2 ≠ m := by
            rintro rfl; exact (mem_I1.mp hm) (mem_I0.mp hi2)
          rw [hnlt hc]; exact (l0_swap_le _ hm hne _).trans ih
  have hdec := lemma_4_1 hs hsn f hf hbdd Lf hLf L2 hL2pos hL2 x hrun
  set δ : ℕ → ℝ := fun k => f (x k) - f (x (k + 1)) with hδdef
  have hδnn : ∀ k, 0 ≤ δ k := by
    intro k
    have h0 : 0 ≤ 1 / (2 * L2) := by positivity
    rcases (hle k).lt_or_eq with h | h
    · exact (mul_nonneg h0 (maxSq_nonneg _ _)).trans (hdec.1 k h)
    · have := hdec.2 k h
      unfold Aval at this
      exact ((mul_nonneg h0 (maxSq_nonneg _ _)).trans (le_max_left _ _)).trans this
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hanti : Antitone (fun k => f (x k)) :=
      antitone_nat_of_succ_le (fun k => by have := hδnn k; simp only [hδdef] at this; linarith)
    have hbddb : BddBelow (Set.range (fun k => f (x k))) := by
      obtain ⟨γ, hγ⟩ := hbdd
      exact ⟨γ, by rintro _ ⟨k, rfl⟩; exact hγ _⟩
    have hlim := tendsto_atTop_ciInf hanti hbddb
    have := hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at this
    exact this
  -- the first-term bound
  have hfirst : ∀ k i, (x k i ≠ 0 ∨ l0 (x k) < s) →
      (gradient f (x k) i) ^ 2 ≤ 2 * L2 * δ k := by
    intro k i hor
    rcases (hle k).lt_or_eq with h | h
    · exact (sq_le_maxSq (Finset.mem_univ i) _).trans (le_of_half hL2pos (hdec.1 k h))
    · have hi : i ∈ I1 (x k) := by
        rcases hor with h' | h'
        · exact mem_I1.mpr h'
        · omega
      have := hdec.2 k h
      unfold Aval at this
      exact (sq_le_maxSq hi _).trans (le_of_half hL2pos ((le_max_left _ _).trans this))
  -- the swap-step bound
  have hD2 : ∀ k, l0 (x k) = s → ∀ i ∈ I0 (x k), ∃ m ∈ I1 (x k),
      (∀ j ∈ I1 (x k), |x k m| ≤ |x k j|) ∧
      (gradient f (x k) i) ^ 2 ≤ 2 * L2 * δ k + 2 * L2 * (|x k m| * |gradient f (x k) m|)
        + L2 ^ 2 * (x k m) ^ 2 := by
    intro k hk i hi
    obtain ⟨i1, T1, i2, m, T2, hi1, _, hi2, hmax2, hm, hmin_m, hT2, hlt, hnlt⟩ :=
      (hrun.2 k).2 hk
    refine ⟨m, hm, hmin_m, ?_⟩
    set y := x k with hy
    set g := gradient f y with hgdef
    set t : ℝ := -(g i2) / L2 with ht
    have hne : m ≠ i2 := by
      rintro rfl; exact (mem_I1.mp hm) (mem_I0.mp hi2)
    have hx1 : f (x (k + 1)) ≤
        f (y - EuclideanSpace.single m (y m) + EuclideanSpace.single i2 t) := by
      by_cases hc : f (y + EuclideanSpace.single i1 T1) <
          f (y - EuclideanSpace.single m (y m) + EuclideanSpace.single i2 T2)
      · rw [hlt hc]; exact hc.le.trans (hT2 t)
      · rw [hnlt hc]; exact hT2 t
    set d : EuclideanSpace ℝ (Fin n) :=
      -EuclideanSpace.single m (y m) + EuclideanSpace.single i2 t with hd
    have hdy : y - EuclideanSpace.single m (y m) + EuclideanSpace.single i2 t = y + d := by
      rw [hd, sub_eq_add_neg, add_assoc]
    have hdsupp : ∀ k : Fin n, k ≠ m → k ≠ i2 → d k = 0 := by
      intro k h1 h2
      simp [hd, h1, h2]
    have h26 := lemma_2_6 f hf hbdd Lf hLf L2 hL2 m i2 hne y d hdsupp
    have hinner : ⟪gradient f y, d⟫ = -(y m) * g m + t * g i2 := by
      rw [hd, inner_add_right, inner_neg_right, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_right]
      simp [hgdef]
    have hnorm : ‖d‖ ^ 2 = (y m) ^ 2 + t ^ 2 := by
      rw [hd, norm_add_sq_real, norm_neg, PiLp.norm_single,
        PiLp.norm_single, inner_neg_left, EuclideanSpace.inner_single_right]
      simp [Ne.symm hne]
    rw [← hdy, hinner, hnorm] at h26
    have ht1 : t * g i2 = -((g i2) ^ 2 / L2) := by rw [ht]; ring
    have ht2 : L2 / 2 * t ^ 2 = (g i2) ^ 2 / (2 * L2) := by
      rw [ht]; field_simp
    have hδk : δ k = f y - f (x (k + 1)) := rfl
    have hmain : (g i2) ^ 2 / (2 * L2) ≤ δ k - y m * g m + L2 / 2 * (y m) ^ 2 := by
      have : L2 / 2 * ((y m) ^ 2 + t ^ 2) = L2 / 2 * (y m) ^ 2 + L2 / 2 * t ^ 2 := by ring
      rw [this, ht1, ht2] at h26
      have e : (g i2) ^ 2 / (2 * L2) = (g i2) ^ 2 / L2 - (g i2) ^ 2 / (2 * L2) := by
        field_simp; ring
      linarith
    rw [div_le_iff₀ (by positivity)] at hmain
    have hgi : (g i) ^ 2 ≤ (g i2) ^ 2 := sq_le_sq.mpr (hmax2 i hi)
    have hab : -(y m * g m) ≤ |y m| * |g m| := by
      rw [← abs_mul]; exact neg_le_abs _
    nlinarith
  have hcoord : ∀ j : Fin n, Continuous fun y : EuclideanSpace ℝ (Fin n) => y j :=
    fun j => by fun_prop
  have hgcoord : ∀ j : Fin n, Continuous fun y : EuclideanSpace ℝ (Fin n) => gradient f y j :=
    fun j => (hcoord j).comp hg
  have hδ2 : Tendsto (fun k => 2 * L2 * δ k) atTop (𝓝 0) := by
    simpa using hδ.const_mul (2 * L2)
  -- a neighbourhood of `x*` on which the support of `x*` stays nonzero
  set U1 : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ j ∈ I1 xstar, y j ≠ 0} with hU1def
  have hU1 : U1 ∈ 𝓝 xstar := by
    have : ∀ᶠ y in 𝓝 xstar, ∀ j ∈ I1 xstar, y j ≠ 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj =>
        ((hcoord j).tendsto xstar).eventually_ne (mem_I1.mp hj)
    exact this
  have hsub : ∀ y ∈ U1, I1 xstar ⊆ I1 y := fun y hy j hj => mem_I1.mpr (hy j hj)
  obtain ⟨k0, hk0⟩ := (mapClusterPt_iff_frequently.mp hacc U1 hU1).exists
  have hl0 : l0 xstar ≤ s := (Finset.card_le_card (hsub _ hk0)).trans (hle k0)
  -- `∇ᵢ f(x*) = 0` on the support of `x*`
  have hI1 : ∀ i ∈ I1 xstar, gradient f xstar i = 0 := by
    intro i hi
    have hU : {y : EuclideanSpace ℝ (Fin n) | y i ≠ 0} ∈ 𝓝 xstar :=
      ((hcoord i).tendsto xstar).eventually_ne (mem_I1.mp hi)
    have h := cluster_le hacc (φ := fun y => (gradient f y i) ^ 2) (ψ := fun _ => 0)
      ((hgcoord i).pow 2).continuousAt continuousAt_const hδ2 hU
      (fun k hk => by simpa using hfirst k i (Or.inl hk))
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))
  have hI0 : ∀ i ∈ I0 xstar, |gradient f xstar i| ≤ L2 * Ms s xstar := by
    intro i hi
    rcases hl0.lt_or_eq with hlt | heq
    · -- `‖x*‖₀ < s`: then `∇ᵢ f(x*) = 0`
      set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
        2 * L2 * (‖y - xstar‖ * ‖gradient f y‖) + L2 ^ 2 * ‖y - xstar‖ ^ 2 with hψ
      have hψnn : ∀ y, 0 ≤ ψ y := fun y => by positivity
      have hbound : ∀ k, x k ∈ Set.univ →
          (gradient f (x k) i) ^ 2 ≤ 2 * L2 * δ k + ψ (x k) := by
        intro k _
        rcases (hle k).lt_or_eq with h | h
        · linarith [hfirst k i (Or.inr h), hψnn (x k)]
        · by_cases hxi : x k i = 0
          · obtain ⟨m, hm, hmin, hb⟩ := hD2 k h i (mem_I0.mpr hxi)
            obtain ⟨j, hjk, hjs⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := I1 xstar) (t := I1 (x k)) (by rw [card_I1, card_I1, h]; exact hlt)
            have hxs : xstar j = 0 := by
              by_contra hc; exact hjs (mem_I1.mpr hc)
            have hxm : |x k m| ≤ ‖x k - xstar‖ := by
              refine (hmin j hjk).trans ?_
              have := PiLp.norm_apply_le (x k - xstar) j
              simpa [hxs] using this
            have hgm : |gradient f (x k) m| ≤ ‖gradient f (x k)‖ := by
              simpa using PiLp.norm_apply_le (gradient f (x k)) m
            have h1 : |x k m| * |gradient f (x k) m| ≤ ‖x k - xstar‖ * ‖gradient f (x k)‖ :=
              mul_le_mul hxm hgm (abs_nonneg _) (norm_nonneg _)
            have h2 : (x k m) ^ 2 ≤ ‖x k - xstar‖ ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxm 2
            have hL : 0 ≤ 2 * L2 := by positivity
            have hL' : 0 ≤ L2 ^ 2 := by positivity
            simp only [hψ]
            nlinarith [mul_le_mul_of_nonneg_left h1 hL, mul_le_mul_of_nonneg_left h2 hL']
          · linarith [hfirst k i (Or.inl hxi), hψnn (x k)]
      have hψc : Continuous ψ := by rw [hψ]; fun_prop
      have h := cluster_le hacc (φ := fun y => (gradient f y i) ^ 2) (ψ := ψ)
        ((hgcoord i).pow 2).continuousAt hψc.continuousAt hδ2 Filter.univ_mem hbound
      have h0 : ψ xstar = 0 := by simp [hψ]
      rw [h0] at h
      have : gradient f xstar i = 0 :=
        pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))
      rw [this, abs_zero]
      exact mul_nonneg hL2pos.le (Ms_nonneg _ _)
    · -- `‖x*‖₀ = s`: the support is eventually that of `x*`
      obtain ⟨j0, hj0, hMs⟩ := Ms_exists hs hsn.le heq
      set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
        ∑ j ∈ I1 xstar, |gradient f y j| with hG
      set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
        2 * L2 * (|y j0| * G y) + L2 ^ 2 * (y j0) ^ 2 with hψ
      have hbound : ∀ k, x k ∈ U1 →
          (gradient f (x k) i) ^ 2 ≤ 2 * L2 * δ k + ψ (x k) := by
        intro k hk
        have heqI : I1 xstar = I1 (x k) := Finset.eq_of_subset_of_card_le (hsub _ hk)
          (by rw [card_I1, card_I1, heq]; exact hle k)
        have hlk : l0 (x k) = s := by rw [← card_I1, ← heqI, card_I1, heq]
        have hik : i ∈ I0 (x k) := by
          rw [mem_I0]
          by_contra hne
          have h1 : i ∈ I1 xstar := by rw [heqI]; exact mem_I1.mpr hne
          exact (mem_I1.mp h1) (mem_I0.mp hi)
        obtain ⟨m, hm, hmin, hb⟩ := hD2 k hlk i hik
        have hj0k : j0 ∈ I1 (x k) := by rw [← heqI]; exact mem_I1.mpr hj0
        have hxm : |x k m| ≤ |x k j0| := hmin j0 hj0k
        have hms : m ∈ I1 xstar := by rw [heqI]; exact hm
        have hgm : |gradient f (x k) m| ≤ G (x k) :=
          Finset.single_le_sum (f := fun j => |gradient f (x k) j|)
            (fun j _ => abs_nonneg _) hms
        have hG0 : 0 ≤ G (x k) := Finset.sum_nonneg fun j _ => abs_nonneg _
        have h1 : |x k m| * |gradient f (x k) m| ≤ |x k j0| * G (x k) :=
          mul_le_mul hxm hgm (abs_nonneg _) (abs_nonneg _)
        have h2 : (x k m) ^ 2 ≤ (x k j0) ^ 2 := by
          rw [← sq_abs, ← sq_abs (x k j0)]; exact pow_le_pow_left₀ (abs_nonneg _) hxm 2
        have hL : 0 ≤ 2 * L2 := by positivity
        have hL' : 0 ≤ L2 ^ 2 := by positivity
        simp only [hψ]
        nlinarith [mul_le_mul_of_nonneg_left h1 hL, mul_le_mul_of_nonneg_left h2 hL']
      have hψc : Continuous ψ := by
        have : Continuous G := by
          rw [hG]; exact continuous_finsetSum _ fun j _ => (hgcoord j).abs
        rw [hψ]
        exact ((continuous_const.mul (((hcoord j0).abs).mul this))).add
          (continuous_const.mul ((hcoord j0).pow 2))
      have h := cluster_le hacc (φ := fun y => (gradient f y i) ^ 2) (ψ := ψ)
        ((hgcoord i).pow 2).continuousAt hψc.continuousAt hδ2 hU1 hbound
      have hGs : G xstar = 0 := Finset.sum_eq_zero fun j hj => by rw [hI1 j hj, abs_zero]
      have h0 : ψ xstar = (L2 * |xstar j0|) ^ 2 := by
        simp only [hψ, hGs, mul_zero, zero_add, mul_pow, sq_abs]
      rw [h0] at h
      have := sq_le_sq.mp h
      rw [abs_of_nonneg (by positivity : 0 ≤ L2 * |xstar j0|)] at this
      rw [hMs]; exact this
  exact ⟨hl0, (lemma_2_2 hs hsn f hf hbdd L2 hL2pos xstar).mpr ⟨hl0, hI0, hI1⟩⟩

end SparseNLO.Partial

theorem solution {n s : ℕ} (hs : 0 < s) (hsn : s < n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ 1 f) (hbdd : ∃ γ : ℝ, ∀ x, γ ≤ f x)
    (Lf : NNReal) (hLf : LipschitzWith Lf (gradient f))
    (L2 : ℝ) (hL2pos : 0 < L2) (hL2 : SparseNLO.Partial.LocalLipschitz f L2)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (hrun : SparseNLO.Partial.IsPartialRun f s x)
    (xstar : EuclideanSpace ℝ (Fin n)) (hacc : MapClusterPt xstar atTop x) :
    SparseNLO.Partial.IsLStationary f s L2 xstar :=
  SparseNLO.Partial.main hs hsn f hf hbdd Lf hLf L2 hL2pos hL2 x hrun xstar hacc
