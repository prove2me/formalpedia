-- Prove2me | solution 1 for CumulantFermion.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:58:27.755142+00:00
-- url     : https://prove2.me/submissions/c2419989-7ba4-4ca5-8cca-980a61fc8be8

import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

noncomputable section

open Matrix

open CumulantFermion

/-- The standard basis vector `e_i` of `ℝ^n` (zero when `i ≥ n`). -/
private def ev (n i : ℕ) : Fin n → ℝ := fun l => if l.val = i then 1 else 0

/-- The vectors `v_0 = e_0`, `v_{m+1} = t_m v_m + √(1 − t_m²) e_{m+1}`. -/
private def Vv (n : ℕ) (tt : ℕ → ℝ) : ℕ → (Fin n → ℝ)
  | 0 => ev n 0
  | m + 1 => tt m • Vv n tt m + Real.sqrt (1 - tt m ^ 2) • ev n (m + 1)

private lemma Vv_support {n : ℕ} (tt : ℕ → ℝ) :
    ∀ m (l : Fin n), m < l.val → Vv n tt m l = 0 := by
  intro m
  induction m with
  | zero =>
    intro l hl
    simp only [Vv, ev]
    rw [if_neg (by omega)]
  | succ m ih =>
    intro l hl
    simp only [Vv, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ih l (by omega), if_neg (by omega)]
    ring

private lemma sum_ev_sq {n : ℕ} (i : ℕ) (hi : i < n) : ∑ l : Fin n, ev n i l * ev n i l = 1 := by
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp [ev]
  · intro l _ hl
    have : l.val ≠ i := fun h => hl (Fin.ext h)
    simp [ev, this]
  · simp

private lemma sum_V_ev {n : ℕ} (tt : ℕ → ℝ) (m i : ℕ) (hmi : m < i) :
    ∑ l : Fin n, Vv n tt m l * ev n i l = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  simp only [ev]
  split_ifs with h
  · rw [Vv_support tt m l (by omega), zero_mul]
  · rw [mul_zero]

private lemma Vv_norm {n : ℕ} (tt : ℕ → ℝ) (htt : ∀ q, 0 ≤ tt q ∧ tt q ≤ 1) :
    ∀ m, m < n → ∑ l : Fin n, Vv n tt m l * Vv n tt m l = 1 := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact sum_ev_sq 0 hm
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    have hs : Real.sqrt (1 - tt m ^ 2) ^ 2 = 1 - tt m ^ 2 :=
      Real.sq_sqrt (by nlinarith [htt m])
    have hexp : ∑ l : Fin n, Vv n tt (m + 1) l * Vv n tt (m + 1) l =
        tt m ^ 2 * (∑ l : Fin n, Vv n tt m l * Vv n tt m l) +
          2 * tt m * Real.sqrt (1 - tt m ^ 2) * (∑ l : Fin n, Vv n tt m l * ev n (m + 1) l) +
          Real.sqrt (1 - tt m ^ 2) ^ 2 * (∑ l : Fin n, ev n (m + 1) l * ev n (m + 1) l) := by
      simp only [Vv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hexp, h1, sum_V_ev tt m (m + 1) (by omega), sum_ev_sq (m + 1) hm, hs]
    ring

private lemma Vv_inner {n : ℕ} (tt : ℕ → ℝ) (htt : ∀ q, 0 ≤ tt q ∧ tt q ≤ 1) (m : ℕ) :
    ∀ m', m ≤ m' → m' < n →
      ∑ l : Fin n, Vv n tt m l * Vv n tt m' l = ∏ q ∈ Finset.Ico m m', tt q := by
  intro m' hmm'
  induction m', hmm' using Nat.le_induction with
  | base =>
    intro hm
    rw [Vv_norm tt htt m hm, Finset.Ico_self, Finset.prod_empty]
  | succ m' hmm' ih =>
    intro hm
    rw [Finset.prod_Ico_succ_top hmm', ← ih (by omega)]
    have hexp : ∑ l : Fin n, Vv n tt m l * Vv n tt (m' + 1) l =
        tt m' * (∑ l : Fin n, Vv n tt m l * Vv n tt m' l) +
          Real.sqrt (1 - tt m' ^ 2) * (∑ l : Fin n, Vv n tt m l * ev n (m' + 1) l) := by
      simp only [Vv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hexp, sum_V_ev tt m (m' + 1) (by omega)]
    ring

private lemma mem_prefixSet {n : ℕ} (ω : Equiv.Perm (Fin n)) (i : ℕ) (j : Fin n) :
    j ∈ prefixSet ω i ↔ (ω.symm j).val < i := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨ω.symm j, h, by simp⟩

/-- The interpolation weight is the product of `t` over the steps strictly between the two
positions. -/
private lemma aW_eq_prod {n : ℕ} (ω : Equiv.Perm (Fin n)) (t : Fin (n - 1) → ℝ) (j k : Fin n)
    (hjk : (ω.symm j).val < (ω.symm k).val) :
    aW ω t j k = ∏ q ∈ Finset.Ico (ω.symm j).val (ω.symm k).val,
      (if h : q < n - 1 then t ⟨q, h⟩ else 0) := by
  have hne : j ≠ k := by
    intro h; rw [h] at hjk; exact lt_irrefl _ hjk
  unfold aW
  rw [if_neg hne]
  set a := (ω.symm j).val
  set b := (ω.symm k).val
  have hb : b ≤ n - 1 := by have := (ω.symm k).isLt; omega
  set g : ℕ → ℝ := fun q => if q ∈ Finset.Ico a b then
    (if h : q < n - 1 then t ⟨q, h⟩ else 0) else 1 with hg
  have h1 : ∀ q : Fin (n - 1),
      (if Crosses (prefixSet ω (q.val + 1)) j k then t q else 1) = g q.val := by
    intro q
    simp only [hg, Crosses, mem_prefixSet, Finset.mem_Ico]
    have hq : q.val < n - 1 := q.isLt
    rw [dif_pos hq]
    by_cases hc : a ≤ q.val ∧ q.val < b
    · rw [if_pos hc, if_pos (by omega)]
    · rw [if_neg hc, if_neg (by omega)]
  rw [Finset.prod_congr rfl (fun q _ => h1 q), Fin.prod_univ_eq_prod_range g (n - 1), hg,
    Finset.prod_ite_mem]
  congr 1
  ext q
  simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem solution (n : ℕ) (hn : 1 ≤ n) (ω : Equiv.Perm (Fin n)) (t : Fin (n - 1) → ℝ)
    (ht : t ∈ Set.Icc (0 : Fin (n - 1) → ℝ) 1) :
    ∃ u : Fin n → EuclideanSpace ℝ (Fin n),
      (∀ j, ‖u j‖ = 1) ∧ ∀ j k, aW ω t j k = inner ℝ (u j) (u k) := by
  set tt : ℕ → ℝ := fun q => if h : q < n - 1 then t ⟨q, h⟩ else 0 with htt_def
  have htt : ∀ q, 0 ≤ tt q ∧ tt q ≤ 1 := by
    intro q
    simp only [htt_def]
    split_ifs with h
    · exact ⟨ht.1 ⟨q, h⟩, ht.2 ⟨q, h⟩⟩
    · exact ⟨le_refl 0, zero_le_one⟩
  have hinner : ∀ a b : Fin n,
      inner ℝ (WithLp.toLp 2 (Vv n tt a.val)) (WithLp.toLp 2 (Vv n tt b.val) : EuclideanSpace ℝ (Fin n)) =
        ∑ l : Fin n, Vv n tt a.val l * Vv n tt b.val l := by
    intro a b
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro l _
    simp [real_inner_eq_re_inner, mul_comm]
  refine ⟨fun j => WithLp.toLp 2 (Vv n tt (ω.symm j).val), ?_, ?_⟩
  · intro j
    have h1 : ‖(WithLp.toLp 2 (Vv n tt (ω.symm j).val) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner, Vv_norm tt htt _ (ω.symm j).isLt]
    have h2 : 0 ≤ ‖(WithLp.toLp 2 (Vv n tt (ω.symm j).val) : EuclideanSpace ℝ (Fin n))‖ :=
      norm_nonneg _
    nlinarith [sq_nonneg (‖(WithLp.toLp 2 (Vv n tt (ω.symm j).val) : EuclideanSpace ℝ (Fin n))‖ - 1)]
  · intro j k
    show aW ω t j k = inner ℝ (WithLp.toLp 2 (Vv n tt (ω.symm j).val) : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (Vv n tt (ω.symm k).val))
    rw [hinner]
    by_cases hjk : j = k
    · subst hjk
      unfold aW
      rw [if_pos rfl, Vv_norm tt htt _ (ω.symm j).isLt]
    · have hpos : (ω.symm j).val ≠ (ω.symm k).val := by
        intro h
        apply hjk
        have : ω.symm j = ω.symm k := Fin.ext h
        simpa using congrArg ω this
      rcases lt_or_gt_of_ne hpos with hlt | hgt
      · rw [aW_eq_prod ω t j k hlt, Vv_inner tt htt _ _ hlt.le (ω.symm k).isLt]
      · have hsymm : aW ω t j k = aW ω t k j := by
          unfold aW
          rw [if_neg hjk, if_neg (Ne.symm hjk)]
          apply Finset.prod_congr rfl
          intro q _
          have : Crosses (prefixSet ω (q.val + 1)) j k ↔ Crosses (prefixSet ω (q.val + 1)) k j := by
            unfold Crosses; tauto
          by_cases hc : Crosses (prefixSet ω (q.val + 1)) j k
          · rw [if_pos hc, if_pos (this.mp hc)]
          · rw [if_neg hc, if_neg (fun h => hc (this.mpr h))]
        rw [hsymm, aW_eq_prod ω t k j hgt, ← Vv_inner tt htt _ _ hgt.le (ω.symm j).isLt]
        apply Finset.sum_congr rfl
        intro l _
        ring
