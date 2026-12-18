-- Prove2me | solution 1 for ShapleyFair.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:38:23.936487+00:00
-- url     : https://prove2.me/submissions/d4cc4562-fec9-4f2c-b090-d359ad0e48d6

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

open ShapleyFair Finset

private lemma total_marginals {n m : ℕ} (I : Instance n m) (π : Equiv.Perm (Fin n)) :
    ∑ i, marginalContribution I π i = coalitionValue I univ := by
  let S (k : ℕ) := univ.filter fun j => (π j).val < k
  have step (i : Fin n) : insert i (predecessors π i) = S ((π i).val + 1) := by
    ext j
    simp only [mem_insert, predecessors, S, mem_filter, mem_univ, true_and, Fin.lt_def]
    rw [← π.injective.eq_iff, Fin.ext_iff]
    omega
  calc
    _ = ∑ j : Fin n, (coalitionValue I (S (j.val + 1)) - coalitionValue I (S j.val)) := by
      refine Fintype.sum_equiv π _ _ fun i => ?_
      rw [marginalContribution, step]
      rfl
    _ = ∑ j ∈ range n, (coalitionValue I (S (j+1)) - coalitionValue I (S j)) :=
      Fin.sum_univ_eq_sum_range (fun j => coalitionValue I (S (j+1)) - coalitionValue I (S j)) n
    _ = _ := by
      rw [sum_range_sub (fun k => coalitionValue I (S k))]
      have hall : S n = univ := by ext j; simp [S]
      have hzero : S 0 = ∅ := by simp [S]
      rw [hall, hzero]
      simp [coalitionValue, groupWelfare]

private lemma efficiency {n m : ℕ} (I : Instance n m) :
    ∑ i, shapleyValue I i = coalitionValue I univ := by
  unfold shapleyValue
  rw [← sum_div, sum_comm]
  simp_rw [total_marginals]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem solution {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : I.Valid) (hmax : HasGroupWelfareMaxima I) (hφ : ∀ i, 0 < shapleyValue I i)
    (α : ℝ) (x : Allocation n m) (hsvf : IsSVF I α x) :
    IsWPROP I (shapleyValue I) α x := by
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one hsvf.1
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : 0 < ∑ j, shapleyValue I j := sum_pos (fun j _ => hφ j) univ_nonempty
  have hf : 0 < coalitionValue I univ := (efficiency I) ▸ hs
  refine ⟨hφ, hsvf.1, fun i => ?_⟩
  have hv : I.value i (fullBundle m) ≤ coalitionValue I univ := by
    unfold coalitionValue groupWelfare at hf ⊢
    rw [if_neg univ_nonempty.ne_empty] at hf ⊢
    apply le_csSup
    · by_contra hb
      rw [Real.sSup_of_not_bddAbove hb] at hf
      exact lt_irrefl _ hf
    · refine ⟨fun j => if j = i then fullBundle m else 0, ?_, by simp, ?_, ?_⟩
      · intro j _ e
        by_cases h : j = i <;> simp [h, fullBundle]
      · intro e
        simp [ite_apply]
      · rw [sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji, hI.2]
        · simp
  apply le_trans _ (hsvf.2 i)
  rw [efficiency, div_le_div_iff₀ (by positivity) hα]
  calc
    _ ≤ shapleyValue I i * coalitionValue I univ * α := by gcongr; exact (hφ i).le
    _ = _ := by ring
