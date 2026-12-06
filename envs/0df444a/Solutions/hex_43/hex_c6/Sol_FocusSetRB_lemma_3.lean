-- Prove2me | solution 1 for FocusSetRB.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T17:04:31.783378+00:00
-- url     : https://prove2.me/submissions/370345f3-384b-4242-aed0-d8c731ed34ea

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_06.hex_58.Def_FocusSetRB_IsSetExpansionSelector

open FocusSetRB Finset

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma piBar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    0 ≤ piBar y s a := by
  unfold piBar
  split_ifs with h
  · exact div_nonneg (hy0 s a) h.le
  · norm_num

private lemma piBar_sum_one {y : S → Bool → ℝ} (s : S) :
    ∑ a : Bool, piBar y s a = 1 := by
  rw [Fintype.sum_bool]
  unfold piBar
  split_ifs with h
  · rw [← add_div, add_comm (y s true), div_self h.ne']
  · norm_num

private lemma piBar_le_one {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    piBar y s a ≤ 1 := by
  have hsum := piBar_sum_one (y := y) s
  rw [Fintype.sum_bool] at hsum
  cases a <;> linarith [piBar_nonneg hy0 s true, piBar_nonneg hy0 s false]

private lemma muStar_sum_one {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∑ s : S, muStar y s = 1 := by
  simpa [muStar, Fintype.sum_bool, add_comm] using hF.2.2.1

private lemma muStar_mul_piBar {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    muStar y s * piBar y s a = y s a := by
  unfold muStar piBar
  split_ifs with h
  · field_simp [h.ne']
  · have hf : y s false = 0 := by linarith [hy0 s false, hy0 s true]
    have ht : y s true = 0 := by linarith [hy0 s false, hy0 s true]
    cases a <;> simp [hf, ht]

private lemma idealLaw_nonneg {N : ℕ} {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a)
    (x : Fin N → S) (Ahat : Fin N → Bool) : 0 ≤ idealLaw y x Ahat :=
  Finset.prod_nonneg fun i _ => piBar_nonneg hy0 (x i) (Ahat i)

private lemma idealLaw_sum_one {N : ℕ} (y : S → Bool → ℝ) (x : Fin N → S) :
    ∑ Ahat, idealLaw y x Ahat = 1 := by
  unfold idealLaw
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => piBar_sum_one (x i)

private lemma sum_scaledCount {N : ℕ} (x : Fin N → S) (D : Finset (Fin N)) :
    ∑ s : S, scaledCount x D s = frac D := by
  simp only [scaledCount, frac, ← Finset.sum_div]
  congr 1
  have hcard : ∑ s : S, (D.filter fun i => x i = s).card = D.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := x) (s := D) (t := Finset.univ)
      (fun i _ => Finset.mem_univ (x i))
    exact this.symm
  exact_mod_cast hcard

private lemma sum_prod_single {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ι → α → ℝ) (hq : ∀ k, ∑ a, q k a = 1) (i : ι) (f : α → ℝ) :
    ∑ x : ι → α, (∏ k, q k (x k)) * f (x i) = ∑ a, q i a * f a := by
  let F : ι → α → ℝ := fun k a => q k a * if k = i then f a else 1
  have hterm : ∀ x : ι → α, (∏ k, q k (x k)) * f (x i) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hfactor : ∀ k : ι, ∑ a : α, F k a = if k = i then ∑ a, q i a * f a else 1 := by
    intro k
    dsimp [F]
    split_ifs with h
    · subst h; rfl
    · simp [hq k]
  simp_rw [hfactor]
  simp

private lemma sum_prod_pair {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (q : ι → α → ℝ) (hq : ∀ k, ∑ a, q k a = 1) {i j : ι} (hij : i ≠ j) (f g : α → ℝ) :
    ∑ x : ι → α, (∏ k, q k (x k)) * (f (x i) * g (x j)) =
      (∑ a, q i a * f a) * (∑ a, q j a * g a) := by
  let F : ι → α → ℝ := fun k a => q k a * (if k = i then f a else 1) * (if k = j then g a else 1)
  have hterm : ∀ x : ι → α, (∏ k, q k (x k)) * (f (x i) * g (x j)) = ∏ k, F k (x k) := by
    intro x
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum F]
  have hfactor : ∀ k : ι, ∑ a : α, F k a =
        if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1 := by
    intro k
    dsimp [F]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj, hq k]
  simp_rw [hfactor]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj_mem]
  have hji : j ≠ i := hij.symm
  simp only [hji, ↓reduceIte]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
      (if k = i then ∑ a, q i a * f a else if k = j then ∑ a, q j a * g a else 1) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [hrest, mul_one]

private lemma rectifier_diff_bound {N k : ℕ} (hkN : k ≤ N)
    {D : Finset (Fin N)} {Ahat A : Fin N → Bool}
    (hmax : ∀ A' : Fin N → Bool,
      ((k : ℤ) - ((N : ℤ) - D.card) ≤ ((D.filter fun i => A' i = true).card : ℤ) ∧
        ((D.filter fun i => A' i = true).card : ℤ) ≤ k) →
      (D.filter fun i => A' i = Ahat i).card ≤ (D.filter fun i => A i = Ahat i).card) :
    ((D \ D.filter fun i => A i = Ahat i).card : ℝ) ≤
      max (((D.filter fun i => Ahat i = true).card : ℝ) - k) 0 +
      max ((k : ℝ) - ((N : ℝ) - D.card) - ((D.filter fun i => Ahat i = true).card : ℝ)) 0 := by
  set n1 : ℕ := (D.filter fun i => Ahat i = true).card
  set n0 : ℕ := (D.filter fun i => Ahat i = false).card
  have hDN : D.card ≤ N := by
    have := Finset.card_le_univ D
    simpa using this
  have hn10 : n1 + n0 = D.card := by
    have hdisj : Disjoint (D.filter fun i => Ahat i = true) (D.filter fun i => Ahat i = false) := by
      rw [Finset.disjoint_left]
      intro i h1 h0
      have e1 : Ahat i = true := (Finset.mem_filter.mp h1).2
      have e0 : Ahat i = false := (Finset.mem_filter.mp h0).2
      rw [e1] at e0
      exact Bool.noConfusion e0
    have hunion : (D.filter fun i => Ahat i = true) ∪ (D.filter fun i => Ahat i = false) = D := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      cases h : Ahat i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_diff : (D \ D.filter fun i => A i = Ahat i).card +
      (D.filter fun i => A i = Ahat i).card = D.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
  by_cases hhi : k < n1
  · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hhi)
    let A' : Fin N → Bool := fun i => decide (i ∈ T)
    have hfilt : D.filter (fun i => A' i = true) = T := by
      ext i
      simp only [Finset.mem_filter, A', decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hi => ⟨(Finset.mem_filter.mp (hTsub hi)).1, hi⟩⟩
    have hfeas : (k : ℤ) - ((N : ℤ) - D.card) ≤ ((D.filter fun i => A' i = true).card : ℤ) ∧
        ((D.filter fun i => A' i = true).card : ℤ) ≤ k := by
      rw [hfilt, hTcard]
      constructor <;> omega
    have hagree_sub : T ∪ (D.filter fun i => Ahat i = false) ⊆ D.filter fun i => A' i = Ahat i := by
      intro i hi
      rcases Finset.mem_union.mp hi with hiT | hi0
      · have h1 := Finset.mem_filter.mp (hTsub hiT)
        exact Finset.mem_filter.mpr ⟨h1.1, by simp [A', hiT, h1.2]⟩
      · have h0 := Finset.mem_filter.mp hi0
        have hiT : i ∉ T := by
          intro hmem
          have ht := (Finset.mem_filter.mp (hTsub hmem)).2
          rw [h0.2] at ht
          exact Bool.noConfusion ht
        exact Finset.mem_filter.mpr ⟨h0.1, by simp [A', hiT, h0.2]⟩
    have hdisj : Disjoint T (D.filter fun i => Ahat i = false) := by
      rw [Finset.disjoint_left]
      intro i hiT hi0
      have ht := (Finset.mem_filter.mp (hTsub hiT)).2
      have hf := (Finset.mem_filter.mp hi0).2
      rw [ht] at hf
      exact Bool.noConfusion hf
    have hcard_ge : k + n0 ≤ (D.filter fun i => A i = Ahat i).card := by
      calc k + n0
          = (T ∪ D.filter fun i => Ahat i = false).card := by
              rw [Finset.card_union_of_disjoint hdisj, hTcard]
        _ ≤ (D.filter fun i => A' i = Ahat i).card := Finset.card_le_card hagree_sub
        _ ≤ (D.filter fun i => A i = Ahat i).card := hmax A' hfeas
    have hle_nat : (D \ D.filter fun i => A i = Ahat i).card ≤ n1 - k := by omega
    have hle_real : ((D \ D.filter fun i => A i = Ahat i).card : ℝ) ≤ (n1 : ℝ) - k := by
      have h1 : ((D \ D.filter fun i => A i = Ahat i).card : ℝ) ≤ ((n1 - k : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      rw [Nat.cast_sub (Nat.le_of_lt hhi)] at h1
      exact h1
    have hm1 : (n1 : ℝ) - k ≤ max ((n1 : ℝ) - k) 0 := le_max_left _ _
    have hm2 : 0 ≤ max ((k : ℝ) - ((N : ℝ) - D.card) - n1) 0 := le_max_right _ _
    linarith
  · by_cases hlo : (n1 : ℤ) < (k : ℤ) - ((N : ℤ) - D.card)
    · have hNk_le_n0 : N - k ≤ n0 := by omega
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hNk_le_n0
      let A' : Fin N → Bool := fun i => decide (i ∉ F)
      have hFD : F ⊆ D := subset_trans hFsub (Finset.filter_subset _ _)
      have hfilt : D.filter (fun i => A' i = true) = D \ F := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_sdiff, A', decide_eq_true_eq]
      have hcard_DF : (D \ F).card + (N - k) = D.card := by
        rw [← hFcard, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hFD]
      have hfeas : (k : ℤ) - ((N : ℤ) - D.card) ≤ ((D.filter fun i => A' i = true).card : ℤ) ∧
          ((D.filter fun i => A' i = true).card : ℤ) ≤ k := by
        rw [hfilt]
        constructor <;> omega
      have hagree_sub : F ∪ (D.filter fun i => Ahat i = true) ⊆ D.filter fun i => A' i = Ahat i := by
        intro i hi
        rcases Finset.mem_union.mp hi with hiF | hi1
        · have h0 := Finset.mem_filter.mp (hFsub hiF)
          exact Finset.mem_filter.mpr ⟨h0.1, by simp [A', hiF, h0.2]⟩
        · have h1 := Finset.mem_filter.mp hi1
          have hiF : i ∉ F := by
            intro hmem
            have hf := (Finset.mem_filter.mp (hFsub hmem)).2
            rw [h1.2] at hf
            exact Bool.noConfusion hf
          exact Finset.mem_filter.mpr ⟨h1.1, by simp [A', hiF, h1.2]⟩
      have hdisj : Disjoint F (D.filter fun i => Ahat i = true) := by
        rw [Finset.disjoint_left]
        intro i hiF hi1
        have hf := (Finset.mem_filter.mp (hFsub hiF)).2
        have ht := (Finset.mem_filter.mp hi1).2
        rw [ht] at hf
        exact Bool.noConfusion hf
      have hcard_ge : (N - k) + n1 ≤ (D.filter fun i => A i = Ahat i).card := by
        calc (N - k) + n1
            = (F ∪ D.filter fun i => Ahat i = true).card := by
                rw [Finset.card_union_of_disjoint hdisj, hFcard]
          _ ≤ (D.filter fun i => A' i = Ahat i).card := Finset.card_le_card hagree_sub
          _ ≤ (D.filter fun i => A i = Ahat i).card := hmax A' hfeas
      have hle_int : ((D \ D.filter fun i => A i = Ahat i).card : ℤ) ≤
          (k : ℤ) - ((N : ℤ) - D.card) - n1 := by omega
      have hle_real : ((D \ D.filter fun i => A i = Ahat i).card : ℝ) ≤
          (k : ℝ) - ((N : ℝ) - D.card) - n1 := by exact_mod_cast hle_int
      have hm1 : 0 ≤ max ((n1 : ℝ) - k) 0 := le_max_right _ _
      have hm2 : (k : ℝ) - ((N : ℝ) - D.card) - n1 ≤
          max ((k : ℝ) - ((N : ℝ) - D.card) - n1) 0 := le_max_left _ _
      linarith
    · have hfeas : (k : ℤ) - ((N : ℤ) - D.card) ≤ ((D.filter fun i => Ahat i = true).card : ℤ) ∧
          ((D.filter fun i => Ahat i = true).card : ℤ) ≤ k := by
        constructor <;> omega
      have hge := hmax Ahat hfeas
      have hfilt_all : D.filter (fun i => Ahat i = Ahat i) = D := by simp
      rw [hfilt_all] at hge
      have hzero : (D \ D.filter fun i => A i = Ahat i).card = 0 := by omega
      rw [hzero, Nat.cast_zero]
      exact add_nonneg (le_max_right _ _) (le_max_right _ _)

private lemma max_add_max_le_abs {z a b c : ℝ} (hbc : b ≤ c) (hca : c ≤ a) :
    max (z - a) 0 + max (b - z) 0 ≤ |z - c| := by
  by_cases h1 : z ≤ b
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_add, abs_of_nonpos (by linarith)]
    linarith
  · by_cases h2 : a ≤ z
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), add_zero, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), add_zero]
      exact abs_nonneg _

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y))
    {N k : ℕ} (hN : 1 ≤ N) (hk : (k : ℝ) = α * N)
    (sel : (Fin N → S) → Finset (Fin N) → Finset (Fin N) → ℝ)
    (hsel : IsSetExpansionSelector α y sel)
    (rect : (Fin N → S) → Finset (Fin N) → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hrect : IsRectifier k rect)
    (x : Fin N → S) (Dprev D : Finset (Fin N)) (hD : 0 < sel x Dprev D) :
    ∑ Ahat, idealLaw y x Ahat *
        ∑ A, rect x D Ahat A * frac (D \ D.filter fun i => A i = Ahat i) ≤
      1 / Real.sqrt N + 1 / N := by
  have hF := hy.1
  have hy0 := hF.2.2.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hkN : k ≤ N := by
    have : (k : ℝ) < (N : ℝ) := by rw [hk]; nlinarith
    exact_mod_cast this.le
  have hslack : 0 ≤ slack α y x D := by
    have hs := hsel.2 x Dprev D hD
    by_cases hpos : 0 < slack α y x Dprev
    · exact (hs.1 hpos).2.1
    · exact (hs.2 hpos).2.1
  set C : ℝ := ∑ i ∈ D, piBar y (x i) true
  have hC_eq : C / (N : ℝ) = ∑ s : S, scaledCount x D s * piBar y s true := by
    have hsc : ∀ s, scaledCount x D s = ∑ i ∈ D, if x i = s then (1 : ℝ) / N else 0 := by
      intro s
      simp [scaledCount, Finset.sum_ite, div_eq_mul_inv]
    calc C / (N : ℝ)
        = ∑ i ∈ D, ((1 : ℝ) / N) * piBar y (x i) true := by
            simp only [C, Finset.sum_div, one_div_mul_eq_div]
      _ = ∑ i ∈ D, ∑ s : S, (if x i = s then (1 : ℝ) / N else 0) * piBar y s true := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ s : S, scaledCount x D s * piBar y s true := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hsc s, Finset.sum_mul]
  have hmu_pi : ∑ s : S, muStar y s * piBar y s true = α := by
    simp_rw [muStar_mul_piBar hy0]
    exact hF.1
  have hC_dev : |C / (N : ℝ) - α * frac D| ≤ beta α * (1 - frac D) := by
    have hsum0 : ∑ s : S, (scaledCount x D s - frac D * muStar y s) = 0 := by
      rw [Finset.sum_sub_distrib, sum_scaledCount, ← Finset.mul_sum, muStar_sum_one hF, mul_one,
        sub_self]
    have hrew : C / (N : ℝ) - α * frac D =
        ∑ s : S, (scaledCount x D s - frac D * muStar y s) * (piBar y s true - 1 / 2) := by
      calc C / (N : ℝ) - α * frac D
          = (∑ s : S, scaledCount x D s * piBar y s true) -
              frac D * ∑ s : S, muStar y s * piBar y s true := by rw [hC_eq, hmu_pi]; ring
        _ = ∑ s : S, (scaledCount x D s - frac D * muStar y s) * piBar y s true := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : S, (scaledCount x D s - frac D * muStar y s) * (piBar y s true - 1 / 2) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
    rw [hrew]
    calc |∑ s : S, (scaledCount x D s - frac D * muStar y s) * (piBar y s true - 1 / 2)|
        ≤ ∑ s : S, |(scaledCount x D s - frac D * muStar y s) * (piBar y s true - 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : S, |scaledCount x D s - frac D * muStar y s| * (1 / 2) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          have hpi0 := piBar_nonneg hy0 s true
          have hpi1 := piBar_le_one hy0 s true
          have habs : |piBar y s true - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = 1 / 2 * l1Dev y x D := by rw [← Finset.sum_mul, mul_comm]; rfl
      _ ≤ beta α * (1 - frac D) := by unfold slack at hslack; linarith
  have hC_range : (k : ℝ) - ((N : ℝ) - D.card) ≤ C ∧ C ≤ (k : ℝ) := by
    have hDN : (D.card : ℝ) ≤ (N : ℝ) := by
      have : D.card ≤ Fintype.card (Fin N) := Finset.card_le_univ D
      simpa using (Nat.cast_le (α := ℝ)).mpr this
    have hmul := mul_le_mul_of_nonneg_left hC_dev hN_pos.le
    have hL : (N : ℝ) * |C / (N : ℝ) - α * frac D| = |C - α * D.card| := by
      calc (N : ℝ) * |C / (N : ℝ) - α * frac D|
          = |(N : ℝ)| * |C / (N : ℝ) - α * frac D| := by rw [abs_of_nonneg hN_pos.le]
        _ = |(N : ℝ) * (C / (N : ℝ) - α * frac D)| := (abs_mul _ _).symm
        _ = |C - α * D.card| := by congr 1; unfold frac; field_simp [hN_pos.ne']
    have hR : (N : ℝ) * (beta α * (1 - frac D)) = beta α * ((N : ℝ) - D.card) := by
      unfold frac; field_simp [hN_pos.ne']
    rw [hL, hR] at hmul
    have habs := abs_sub_le_iff.mp hmul
    have hbeta1 : beta α ≤ α := min_le_left _ _
    have hbeta2 : beta α ≤ 1 - α := min_le_right _ _
    constructor
    · have : beta α * ((N : ℝ) - D.card) ≤ (1 - α) * ((N : ℝ) - D.card) :=
        mul_le_mul_of_nonneg_right hbeta2 (by linarith)
      linarith [hk]
    · have : beta α * ((N : ℝ) - D.card) ≤ α * ((N : ℝ) - D.card) :=
        mul_le_mul_of_nonneg_right hbeta1 (by linarith)
      linarith [hk]
  have hinner : ∀ Ahat : Fin N → Bool,
      ∑ A, rect x D Ahat A * frac (D \ D.filter fun i => A i = Ahat i) ≤
        |((D.filter fun i => Ahat i = true).card : ℝ) - C| / (N : ℝ) := by
    intro Ahat
    have hpt : ∀ A : Fin N → Bool,
        rect x D Ahat A * frac (D \ D.filter fun i => A i = Ahat i) ≤
          rect x D Ahat A * (|((D.filter fun i => Ahat i = true).card : ℝ) - C| / (N : ℝ)) := by
      intro A
      by_cases hA : 0 < rect x D Ahat A
      · refine mul_le_mul_of_nonneg_left ?_ hA.le
        unfold frac
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        have h1 := rectifier_diff_bound hkN (hrect.2.2 x D Ahat A hA).2.2
        have h2 := max_add_max_le_abs hC_range.1 hC_range.2
          (z := ((D.filter fun i => Ahat i = true).card : ℝ))
        linarith
      · have h0 : rect x D Ahat A = 0 := le_antisymm (not_lt.mp hA) (hrect.1 x D Ahat A)
        simp [h0]
    calc ∑ A, rect x D Ahat A * frac (D \ D.filter fun i => A i = Ahat i)
        ≤ ∑ A, rect x D Ahat A * (|((D.filter fun i => Ahat i = true).card : ℝ) - C| / (N : ℝ)) :=
          Finset.sum_le_sum fun A _ => hpt A
      _ = |((D.filter fun i => Ahat i = true).card : ℝ) - C| / (N : ℝ) := by
          rw [← Finset.sum_mul, hrect.2.1 x D Ahat, one_mul]
  let Z : Fin N → Bool → ℝ := fun i a =>
    (if a = true then (1 : ℝ) else 0) - piBar y (x i) true
  have hdev_eq : ∀ Ahat : Fin N → Bool,
      ((D.filter fun i => Ahat i = true).card : ℝ) - C = ∑ i ∈ D, Z i (Ahat i) := by
    intro Ahat
    have hcard : ((D.filter fun i => Ahat i = true).card : ℝ) =
        ∑ i ∈ D, if Ahat i = true then (1 : ℝ) else 0 := by
      simp
    rw [hcard, Finset.sum_sub_distrib]
  have hmean0 : ∀ i : Fin N, ∑ a : Bool, piBar y (x i) a * Z i a = 0 := by
    intro i
    rw [Fintype.sum_bool]
    have hsum := piBar_sum_one (y := y) (x i)
    rw [Fintype.sum_bool] at hsum
    have hpf : piBar y (x i) false = 1 - piBar y (x i) true := by linarith
    simp only [Z, ↓reduceIte, Bool.false_eq_true, hpf]
    ring
  have hvar :
      ∑ Ahat, idealLaw y x Ahat * (((D.filter fun i => Ahat i = true).card : ℝ) - C) ^ 2 ≤ (N : ℝ) := by
    have hexp :
        ∑ Ahat, idealLaw y x Ahat * (((D.filter fun i => Ahat i = true).card : ℝ) - C) ^ 2 =
          ∑ i ∈ D, ∑ a : Bool, piBar y (x i) a * (Z i a) ^ 2 := by
      calc ∑ Ahat, idealLaw y x Ahat * (((D.filter fun i => Ahat i = true).card : ℝ) - C) ^ 2
          = ∑ Ahat : Fin N → Bool, (∏ k, piBar y (x k) (Ahat k)) * (∑ i ∈ D, Z i (Ahat i)) ^ 2 := by
              refine Finset.sum_congr rfl fun Ahat _ => by rw [hdev_eq Ahat]; rfl
        _ = ∑ i ∈ D, ∑ j ∈ D,
              ∑ Ahat : Fin N → Bool, (∏ k, piBar y (x k) (Ahat k)) * (Z i (Ahat i) * Z j (Ahat j)) := by
              have h1 : ∀ Ahat : Fin N → Bool,
                  (∏ k, piBar y (x k) (Ahat k)) * (∑ i ∈ D, Z i (Ahat i)) ^ 2 =
                    ∑ i ∈ D, ∑ j ∈ D, (∏ k, piBar y (x k) (Ahat k)) * (Z i (Ahat i) * Z j (Ahat j)) := by
                intro Ahat
                rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
              simp_rw [h1]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i ∈ D, ∑ a : Bool, piBar y (x i) a * (Z i a) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [← Finset.add_sum_erase _ _ hi]
              have hzero : ∑ j ∈ D.erase i,
                  ∑ Ahat : Fin N → Bool, (∏ k, piBar y (x k) (Ahat k)) * (Z i (Ahat i) * Z j (Ahat j)) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hji : j ≠ i := (Finset.mem_erase.mp hj).1
                rw [sum_prod_pair (fun k => piBar y (x k)) (fun k => piBar_sum_one (x k))
                  hji.symm (Z i) (Z j), hmean0 i, zero_mul]
              rw [hzero, add_zero]
              simp_rw [← sq]
              exact sum_prod_single (fun k => piBar y (x k))
                (fun k => piBar_sum_one (x k)) i (fun a => (Z i a) ^ 2)
    rw [hexp]
    have hsingle : ∀ i ∈ D, ∑ a : Bool, piBar y (x i) a * (Z i a) ^ 2 ≤ 1 := by
      intro i _
      rw [Fintype.sum_bool]
      have hsum := piBar_sum_one (y := y) (x i)
      rw [Fintype.sum_bool] at hsum
      have hp0 := piBar_nonneg hy0 (x i) true
      have hp1 := piBar_le_one hy0 (x i) true
      simp only [Z, ↓reduceIte, Bool.false_eq_true]
      nlinarith
    calc ∑ i ∈ D, ∑ a : Bool, piBar y (x i) a * (Z i a) ^ 2
        ≤ ∑ _i ∈ D, (1 : ℝ) := Finset.sum_le_sum hsingle
      _ = (D.card : ℝ) := by simp
      _ ≤ (N : ℝ) := by
          have : D.card ≤ Fintype.card (Fin N) := Finset.card_le_univ D
          simpa using (Nat.cast_le (α := ℝ)).mpr this
  have habs_exp :
      ∑ Ahat, idealLaw y x Ahat * |((D.filter fun i => Ahat i = true).card : ℝ) - C| ≤
        Real.sqrt N := by
    have hcs :
        (∑ Ahat, idealLaw y x Ahat * |((D.filter fun i => Ahat i = true).card : ℝ) - C|) ^ 2 ≤
          ∑ Ahat, idealLaw y x Ahat * (((D.filter fun i => Ahat i = true).card : ℝ) - C) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun Ahat => Real.sqrt (idealLaw y x Ahat))
        (fun Ahat => Real.sqrt (idealLaw y x Ahat) *
          |((D.filter fun i => Ahat i = true).card : ℝ) - C|)
      have h1 : ∀ Ahat, Real.sqrt (idealLaw y x Ahat) *
          (Real.sqrt (idealLaw y x Ahat) * |((D.filter fun i => Ahat i = true).card : ℝ) - C|) =
          idealLaw y x Ahat * |((D.filter fun i => Ahat i = true).card : ℝ) - C| := by
        intro Ahat; rw [← mul_assoc, Real.mul_self_sqrt (idealLaw_nonneg hy0 x Ahat)]
      have h2 : ∀ Ahat, (Real.sqrt (idealLaw y x Ahat)) ^ 2 = idealLaw y x Ahat :=
        fun Ahat => Real.sq_sqrt (idealLaw_nonneg hy0 x Ahat)
      have h3 : ∀ Ahat,
          (Real.sqrt (idealLaw y x Ahat) * |((D.filter fun i => Ahat i = true).card : ℝ) - C|) ^ 2 =
            idealLaw y x Ahat * (((D.filter fun i => Ahat i = true).card : ℝ) - C) ^ 2 := by
        intro Ahat; rw [mul_pow, Real.sq_sqrt (idealLaw_nonneg hy0 x Ahat), sq_abs]
      simp_rw [h1, h2, h3, idealLaw_sum_one, one_mul] at h
      exact h
    have hsq : (∑ Ahat, idealLaw y x Ahat * |((D.filter fun i => Ahat i = true).card : ℝ) - C|) ^ 2 ≤
        (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt hN_pos.le]
      exact le_trans hcs hvar
    have h1 : 0 ≤ ∑ Ahat, idealLaw y x Ahat * |((D.filter fun i => Ahat i = true).card : ℝ) - C| :=
      Finset.sum_nonneg fun Ahat _ => mul_nonneg (idealLaw_nonneg hy0 x Ahat) (abs_nonneg _)
    have h2 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    nlinarith
  calc ∑ Ahat, idealLaw y x Ahat *
        ∑ A, rect x D Ahat A * frac (D \ D.filter fun i => A i = Ahat i)
      ≤ ∑ Ahat, idealLaw y x Ahat *
          (|((D.filter fun i => Ahat i = true).card : ℝ) - C| / (N : ℝ)) :=
        Finset.sum_le_sum fun Ahat _ =>
          mul_le_mul_of_nonneg_left (hinner Ahat) (idealLaw_nonneg hy0 x Ahat)
    _ = (∑ Ahat, idealLaw y x Ahat * |((D.filter fun i => Ahat i = true).card : ℝ) - C|) / (N : ℝ) := by
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
    _ ≤ Real.sqrt N / (N : ℝ) := div_le_div_of_nonneg_right habs_exp hN_pos.le
    _ = 1 / Real.sqrt N := by
        have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        rw [div_eq_div_iff hN_pos.ne' hsqN, one_mul, Real.mul_self_sqrt hN_pos.le]
    _ ≤ 1 / Real.sqrt N + 1 / (N : ℝ) := by
        have : 0 ≤ 1 / (N : ℝ) := by positivity
        linarith
