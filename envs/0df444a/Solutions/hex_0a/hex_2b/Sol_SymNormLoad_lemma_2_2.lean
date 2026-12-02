-- Prove2me | solution 1 for SymNormLoad.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:11.653156+00:00
-- url     : https://prove2.me/submissions/fcb3ef62-3542-4a08-8fb1-4581e8dadc6d

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_49.hex_5f.Def_SymNormLoad_phi
import Definitions.hex_8d.hex_b6.Def_SymNormLoad_kthLargest
import Definitions.hex_4b.hex_42.Def_SymNormLoad_countAbove

section
namespace SymNormLoad
namespace Dev.L22

variable {M : ℕ} {Ψ : (Fin M → ℝ) → ℝ}

lemma phi_zero (hΨ : IsMonotoneSymmetricNorm Ψ) : phi Ψ 0 = 0 := by
  have h0 : flatVec M 0 = (0 : ℝ) • (0 : Fin M → ℝ) := by
    funext i; simp [flatVec]
  have := hΨ.smul 0 (0 : Fin M → ℝ)
  unfold phi
  rw [h0, this]; simp

lemma flatVec_nonneg (k : ℕ) : 0 ≤ flatVec M k := by
  intro i; unfold flatVec; split_ifs <;> simp

lemma kth_nonneg (x : Fin M → ℝ) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ kthLargest x k := by
  unfold kthLargest
  split_ifs
  · exact hx _
  · exact le_rfl

lemma kth_eq (x : Fin M → ℝ) (u : ℕ) (hu : u < M) :
    kthLargest x (u + 1) = x (Tuple.sort x ⟨M - 1 - u, by omega⟩) := by
  unfold kthLargest
  rw [dif_pos (by omega)]
  congr 2
  apply Fin.ext
  simp only
  omega

lemma kth_big (x : Fin M → ℝ) (u : ℕ) (hu : M ≤ u) : kthLargest x (u + 1) = 0 := by
  unfold kthLargest
  rw [dif_neg (by omega)]

lemma lower (hΨ : IsMonotoneSymmetricNorm Ψ) (x : Fin M → ℝ) (hx : 0 ≤ x) (k : ℕ)
    (hk1 : 1 ≤ k) (hkM : k ≤ M) : kthLargest x k * phi Ψ k ≤ Ψ x := by
  have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  have ha := kth_nonneg x hx k
  have hk : kthLargest x k = x (Tuple.sort x ⟨M - k, by omega⟩) := by
    unfold kthLargest; rw [dif_pos ⟨hk1, hkM⟩]
  have hle : kthLargest x k • (flatVec M k ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin M))) ≤
      x ∘ Tuple.sort x := by
    intro j
    simp only [Pi.smul_apply, Function.comp, flatVec, Fin.revPerm_apply, Fin.val_rev,
      smul_eq_mul]
    split_ifs with h
    · rw [mul_one, hk]
      exact hmono (show (⟨M - k, by omega⟩ : Fin M) ≤ j from by
        rw [Fin.le_def]; simp only; omega)
    · rw [mul_zero]; exact hx _
  calc kthLargest x k * phi Ψ k
      = Ψ (kthLargest x k • (flatVec M k ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin M)))) := by
        rw [hΨ.smul, hΨ.perm, abs_of_nonneg ha]; rfl
    _ ≤ Ψ (x ∘ Tuple.sort x) := hΨ.mono _ _ (fun j => by
        simp only [Pi.smul_apply, Function.comp, smul_eq_mul, Pi.zero_apply]
        exact mul_nonneg ha (flatVec_nonneg _ _)) hle
    _ = Ψ x := hΨ.perm _ x

lemma tri_sum (hΨ : IsMonotoneSymmetricNorm Ψ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin M → ℝ) : Ψ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := hΨ.smul 0 (0 : Fin M → ℝ)
    simp at this; simp [this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hΨ.triangle _ _).trans (by linarith)

/-- antitone `c u = x↓_{u+1}` -/
lemma c_anti (x : Fin M → ℝ) (hx : 0 ≤ x) (u : ℕ) :
    kthLargest x (u + 2) ≤ kthLargest x (u + 1) := by
  by_cases hu : u + 1 < M
  · rw [kth_eq x (u + 1) hu, kth_eq x u (by omega)]
    exact Tuple.monotone_sort x (by rw [Fin.le_def]; simp only; omega)
  · rw [kth_big x (u + 1) (by omega)]; exact kth_nonneg x hx _

lemma tele (c : ℕ → ℝ) (m : ℕ) : ∀ n, m ≤ n →
    ∑ u ∈ Finset.range n, (if m ≤ u then c u - c (u + 1) else 0) = c m - c n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero]; · ring
    intro u hu; rw [if_neg]; simp at hu; omega
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, if_pos hn]; ring

lemma decomp (x : Fin M → ℝ) (j : Fin M) :
    x (Tuple.sort x j) = ∑ u ∈ Finset.range M,
      (kthLargest x (u + 1) - kthLargest x (u + 2)) *
        (flatVec M (u + 1) ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin M))) j := by
  have h := tele (fun u => kthLargest x (u + 1)) (M - 1 - j.val) M (by omega)
  have e : ∀ u ∈ Finset.range M, (kthLargest x (u + 1) - kthLargest x (u + 2)) *
        (flatVec M (u + 1) ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin M))) j =
      (if M - 1 - j.val ≤ u then kthLargest x (u + 1) - kthLargest x (u + 1 + 1) else 0) := by
    intro u hu
    simp only [Function.comp, flatVec, Fin.revPerm_apply, Fin.val_rev]
    have : (M - (j.val + 1) < u + 1) ↔ (M - 1 - j.val ≤ u) := by omega
    by_cases hc : M - 1 - j.val ≤ u
    · rw [if_pos (this.2 hc), if_pos hc, mul_one]
    · rw [if_neg (fun h => hc (this.1 h)), if_neg hc, mul_zero]
  rw [Finset.sum_congr rfl e, h, kth_big x M le_rfl, sub_zero,
    kth_eq x (M - 1 - j.val) (by omega)]
  congr 2
  apply Fin.ext; simp only; omega

lemma upper_sum (hΨ : IsMonotoneSymmetricNorm Ψ) (x : Fin M → ℝ) (hx : 0 ≤ x) :
    Ψ x ≤ ∑ u ∈ Finset.range M,
      (kthLargest x (u + 1) - kthLargest x (u + 2)) * phi Ψ (u + 1) := by
  have h1 : x ∘ Tuple.sort x = ∑ u ∈ Finset.range M,
      (kthLargest x (u + 1) - kthLargest x (u + 2)) •
        (flatVec M (u + 1) ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin M))) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
    have := decomp x j
    simpa only [Function.comp] using this
  calc Ψ x = Ψ (x ∘ Tuple.sort x) := (hΨ.perm _ x).symm
    _ = _ := by rw [h1]
    _ ≤ _ := tri_sum hΨ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hΨ.smul, hΨ.perm, abs_of_nonneg (sub_nonneg.2 (c_anti x hx u))]; rfl

lemma countAbove_eq (x : Fin M → ℝ) (t : ℝ) :
    countAbove x t = (Finset.univ.filter (fun j => t < x (Tuple.sort x j))).card := by
  unfold countAbove
  symm
  exact Finset.card_equiv (Tuple.sort x) (by intro i; simp)

lemma countAbove_le (x : Fin M → ℝ) (t : ℝ) : countAbove x t ≤ M := by
  unfold countAbove
  calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := by simp

lemma count_iff (x : Fin M → ℝ) (t : ℝ) (u : ℕ) (hu : u < M) :
    u + 1 ≤ countAbove x t ↔ t < kthLargest x (u + 1) := by
  rw [kth_eq x u hu, countAbove_eq]
  have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  set m : Fin M := ⟨M - 1 - u, by omega⟩ with hm
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ.filter (fun j => t < x (Tuple.sort x j))) ⊆ Finset.Ioi m := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Ioi]
      by_contra hjm
      push_neg at hjm
      have := hmono hjm
      simp only [Function.comp] at this
      linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at this
    simp only [hm] at this
    omega
  · intro h
    have hsub : Finset.Ici m ⊆ (Finset.univ.filter (fun j => t < x (Tuple.sort x j))) := by
      intro j hj
      simp only [Finset.mem_Ici] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hmono hj
      simp only [Function.comp] at this
      linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_Ici] at this
    simp only [hm] at this
    omega

lemma ind_int (a : ℝ) (ha : 0 ≤ a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => if t < a then (1 : ℝ) else 0) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (if t < a then (1 : ℝ) else 0) = a := by
  have hz : ∀ t ∈ Set.Ioi (0 : ℝ) \ Set.Ioo 0 a, (if t < a then (1 : ℝ) else 0) = 0 := by
    intro t ht
    rw [if_neg]
    intro h
    exact ht.2 ⟨ht.1, h⟩
  have hI : MeasureTheory.IntegrableOn (fun t : ℝ => if t < a then (1 : ℝ) else 0)
      (Set.Ioo 0 a) := by
    refine (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun ?_ measurableSet_Ioo
    intro t ht; simp [ht.2]
  refine ⟨hI.of_forall_diff_eq_zero measurableSet_Ioi hz, ?_⟩
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    Set.Ioo_subset_Ioi_self hz]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1 : ℝ))
    (fun t ht => by simp [ht.2])]
  simp [ha]

lemma int_phiN (hΨ : IsMonotoneSymmetricNorm Ψ) (x : Fin M → ℝ) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi (0 : ℝ), phi Ψ (countAbove x t) =
      ∑ u ∈ Finset.range M, (phi Ψ (u + 1) - phi Ψ u) * kthLargest x (u + 1) := by
  have hpt : ∀ t, phi Ψ (countAbove x t) = ∑ u ∈ Finset.range M,
      (phi Ψ (u + 1) - phi Ψ u) * (if t < kthLargest x (u + 1) then (1 : ℝ) else 0) := by
    intro t
    have e : ∀ u ∈ Finset.range M, (phi Ψ (u + 1) - phi Ψ u) *
        (if t < kthLargest x (u + 1) then (1 : ℝ) else 0) =
        if u < countAbove x t then phi Ψ (u + 1) - phi Ψ u else 0 := by
      intro u hu
      rw [Finset.mem_range] at hu
      have := count_iff x t u hu
      by_cases h : u < countAbove x t
      · rw [if_pos h, if_pos (this.1 h), mul_one]
      · rw [if_neg h, if_neg (fun h' => h (this.2 h')), mul_zero]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
    have : (Finset.range M).filter (fun u => u < countAbove x t) =
        Finset.range (countAbove x t) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range]
      have := countAbove_le x t
      omega
    rw [this, Finset.sum_range_sub, phi_zero hΨ, sub_zero]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [MeasureTheory.integral_const_mul, (ind_int _ (kth_nonneg x hx _)).2]
  · intro u hu
    exact (ind_int _ (kth_nonneg x hx _)).1.const_mul _

lemma abel (c p : ℕ → ℝ) (n : ℕ) :
    ∑ u ∈ Finset.range n, (c u - c (u + 1)) * p (u + 1) =
      ∑ u ∈ Finset.range n, (p (u + 1) - p u) * c u + p 0 * c 0 - p n * c n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

end Dev.L22

theorem chk_lemma_2_2 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (x : Fin M → ℝ) (hx : 0 ≤ x) :
    (∀ k : ℕ, 1 ≤ k → k ≤ M → kthLargest x k * phi Ψ k ≤ Ψ x) ∧
      Ψ x ≤ ∫ t in Set.Ioi (0 : ℝ), phi Ψ (countAbove x t) := by
  refine ⟨fun k h1 h2 => Dev.L22.lower hΨ x hx k h1 h2, ?_⟩
  rw [Dev.L22.int_phiN hΨ x hx]
  refine (Dev.L22.upper_sum hΨ x hx).trans (le_of_eq ?_)
  rw [Dev.L22.abel (fun u => kthLargest x (u + 1)) (phi Ψ) M]
  rw [Dev.L22.phi_zero hΨ, Dev.L22.kth_big x M le_rfl]
  simp

end SymNormLoad
end

theorem solution : type_of% @SymNormLoad.chk_lemma_2_2 := @SymNormLoad.chk_lemma_2_2
