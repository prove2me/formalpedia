-- Prove2me | solution 1 for MixedPB.seq_phragmen_mixed_pjr_plus_from_supporter_payments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:05:04.775678+00:00
-- url     : https://prove2.me/submissions/11b763f3-5041-469f-ba1a-48b094051db3

import Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
import Theorems.hex_5f.hex_03.Thm_MixedPB_seq_phragmen_load_update_adds_cost
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace PhragMixPJRAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Projects approved by at least one member of `N'`. -/
def touches (I : Instance n P) (N' : Finset (Fin n)) (q : P) : Prop := ∃ i ∈ N', q ∈ I.approvals i

lemma split (I : Instance n P) (N' : Finset (Fin n)) (S T : Finset P) (q : P) (hqT : q ∈ T)
    (hqS : q ∉ S) [DecidablePred (touches I N')] :
    costSet I ((T \ S).filter (touches I N'))
      = costSet I ((T \ insert q S).filter (touches I N'))
        + (if touches I N' q then I.cost q else 0) := by
  unfold costSet
  by_cases hq : touches I N' q
  · rw [if_pos hq]
    have hset : (T \ S).filter (touches I N') = insert q ((T \ insert q S).filter (touches I N')) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hxT, hxS⟩, hx⟩
        by_cases hxq : x = q
        · exact Or.inl hxq
        · exact Or.inr ⟨⟨hxT, fun h => h.elim hxq hxS⟩, hx⟩
      · rintro (rfl | ⟨⟨hxT, hxS⟩, hx⟩)
        · exact ⟨⟨hqT, hqS⟩, hq⟩
        · exact ⟨⟨hxT, fun h => hxS (Or.inr h)⟩, hx⟩
    rw [hset, Finset.sum_insert (by simp)]; ring
  · rw [if_neg hq, add_zero]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hxT, hxS⟩, hx⟩
      refine ⟨⟨hxT, ?_⟩, hx⟩
      rintro (rfl | h)
      · exact hq hx
      · exact hxS h
    · rintro ⟨⟨hxT, hxS⟩, hx⟩
      exact ⟨⟨hxT, fun h => hxS (Or.inr h)⟩, hx⟩

/-- The group's total load grows by at most the cost of the newly bought projects that some
group member approves. -/
lemma group_load (I : Instance n P) (B : ℝ) (N' : Finset (Fin n)) [DecidablePred (touches I N')]
    (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    ∑ i ∈ N', ℓf i ≤ ∑ i ∈ N', ℓ i + costSet I ((T \ S).filter (touches I N')) := by
  induction h with
  | stop ℓ S _ => simp [costSet]
  | step ℓ S ℓf T q t haff ht _ hrest ih =>
    obtain ⟨hsub, -, -, -, -⟩ := seq_phragmen_run_properties I B _ ℓf _ T hrest
    have hqT : q ∈ T := hsub (Finset.mem_insert_self _ _)
    rw [split I N' S T q hqT haff.1]
    have hstep : ∑ i ∈ N', phragmenUpdate I ℓ q t i
        ≤ ∑ i ∈ N', ℓ i + (if touches I N' q then I.cost q else 0) := by
      have hterm : ∀ i, phragmenUpdate I ℓ q t i
          = ℓ i + (if i ∈ supporters I q then max 0 (t - ℓ i) else 0) := by
        intro i
        unfold phragmenUpdate
        split_ifs
        · rcases le_total (ℓ i) t with h | h
          · rw [max_eq_right h, max_eq_right (by linarith)]; ring
          · rw [max_eq_left h, max_eq_left (by linarith)]; ring
        · ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
        Finset.sum_ite_mem]
      have hinc : ∑ i ∈ N' ∩ supporters I q, max 0 (t - ℓ i)
          ≤ (if touches I N' q then I.cost q else 0) := by
        split_ifs with htq
        · unfold phragmenEarned at ht
          rw [← ht]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun i _ _ => le_max_left _ _
        · have : N' ∩ supporters I q = ∅ := by
            ext i
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hi hs
            apply htq
            refine ⟨i, hi, ?_⟩
            unfold supporters at hs; exact (Finset.mem_filter.mp hs).2
          rw [this, Finset.sum_empty]
      linarith
    linarith

lemma key (I : Instance n P) (B : ℝ) (p : P) (N' : Finset (Fin n)) (hN' : N'.Nonempty)
    (hsub : N' ⊆ supporters I p) (π : Fin n → ℝ) (hπ : ∀ i, 0 ≤ π i) (Wt R s0 : ℝ)
    (hs0 : (N'.card : ℝ) * s0 - Wt = I.cost p) (_hs0nn : 0 ≤ s0)
    (hH : ∑ i, π i + R + ((n : ℝ) - N'.card) * s0 + I.cost p ≤ B)
    (ℓ : Fin n → ℝ) (S : Finset P) (ℓf : Fin n → ℝ) (T : Finset P)
    (h : SeqPhragmenRun I B ℓ S ℓf T) :
    AffordableAt I B S p → (∀ i, ℓ i ≤ π i + s0) → costSet I S ≤ ∑ i, ℓ i →
      ∑ i ∈ N', ℓf i ≤ Wt → ∑ i ∈ N', ℓf i ≤ ∑ i ∈ N', π i + R → p ∉ T → False := by
  induction h with
  | stop ℓ S hstop =>
    intro hp _ _ _ _ _
    rcases hstop with hex | hnone
    · have := hex p hp.1; linarith [hp.2]
    · have hemp := hnone p hp
      obtain ⟨i, hi⟩ := hN'
      have := hsub hi
      rw [hemp] at this
      exact Finset.notMem_empty _ this
  | step ℓ S ℓf T q t haffq ht hmin hrest ih =>
    intro hp hℓ hc hW hWR hpT
    obtain ⟨hsubT, -, -, hmono, -⟩ := seq_phragmen_run_properties I B _ ℓf _ T hrest
    have hqp : q ≠ p := by
      rintro rfl; exact hpT (hsubT (Finset.mem_insert_self _ _))
    obtain ⟨hsum, hge, -⟩ := seq_phragmen_load_update_adds_cost I ℓ q t ht
    have hgrp : ∑ i ∈ N', ℓ i ≤ Wt :=
      le_trans (Finset.sum_le_sum fun i _ => le_trans (hge i) (hmono i)) hW
    have hts : t ≤ s0 := by
      by_contra hlt; push_neg at hlt
      have hm := hmin p hp s0 hlt
      unfold phragmenEarned at hm
      have h1 : ∑ i ∈ N', max 0 (s0 - ℓ i) ≤ ∑ i ∈ supporters I p, max 0 (s0 - ℓ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_max_left _ _
      have h2 : ∑ i ∈ N', (s0 - ℓ i) ≤ ∑ i ∈ N', max 0 (s0 - ℓ i) :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    set ℓ' := phragmenUpdate I ℓ q t with hℓ'
    have hℓ'le : ∀ i, ℓ' i ≤ π i + s0 := by
      intro i
      simp only [hℓ', phragmenUpdate]
      split_ifs
      · exact max_le (hℓ i) (by linarith [hπ i])
      · exact hℓ i
    have hsum' : ∑ i, ℓ' i = ∑ i, ℓ i + I.cost q := hsum
    have hcins : costSet I (insert q S) = costSet I S + I.cost q := by
      unfold costSet; rw [Finset.sum_insert haffq.1]; ring
    have hc' : costSet I (insert q S) ≤ ∑ i, ℓ' i := by rw [hcins, hsum']; linarith
    have hpS' : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]; exact ⟨fun h => hqp h.symm, hp.1⟩
    by_cases hp' : costSet I (insert q S) + I.cost p ≤ B
    · exact ih ⟨hpS', hp'⟩ hℓ'le hc' hW hWR hpT
    · push_neg at hp'
      have hsplit := Finset.sum_sdiff (Finset.subset_univ N') (f := ℓ')
      have hsplitπ := Finset.sum_sdiff (Finset.subset_univ N') (f := π)
      have hA : ∑ i ∈ N', ℓ' i ≤ ∑ i ∈ N', π i + R :=
        le_trans (Finset.sum_le_sum fun i _ => hmono i) hWR
      have hBnd : ∑ i ∈ Finset.univ \ N', ℓ' i ≤ ∑ i ∈ Finset.univ \ N', π i + ((n : ℝ) - N'.card) * s0 := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ \ N') => hℓ'le i
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by
            simpa using Finset.card_le_univ N')] at this
        exact this
      linarith

end PhragMixPJRAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (P₀ Q : Finset P)
    (y : P → Fin n → ℝ) (hy0 : ∀ q i, 0 ≤ y q i)
    (hyA : ∀ q i, q ∉ I.approvals i → y q i = 0)
    (hysum : ∀ q ∈ P₀, ∑ i, y q i = I.cost q)
    (hQ : IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget)
      (fun i => ∑ q ∈ P₀, y q i) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      α * (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by
  classical
  obtain ⟨ℓf, hrun⟩ := hQ
  set π : Fin n → ℝ := fun i => ∑ q ∈ P₀, y q i with hπdef
  have hπ : ∀ i, 0 ≤ π i := fun i => Finset.sum_nonneg fun q _ => hy0 q i
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hBpos := I.budget_pos
  intro N' hN' p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpc, hpQ⟩ := hp
  by_contra hviol
  push_neg at hviol
  set Wt := costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) with hWtdef
  set c := I.cost p with hcdef
  have hc := I.cost_pos p
  set k : ℝ := (N'.card : ℝ) with hkdef
  have hk : (1 : ℝ) ≤ k := by rw [hkdef]; exact_mod_cast hN'.card_pos
  have hkn : k ≤ n := by rw [hkdef]; exact_mod_cast (by simpa using Finset.card_le_univ N')
  have hsub : N' ⊆ supporters I p := by
    intro i hi
    unfold supporters; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpc).2 i hi⟩
  obtain ⟨hP0Q, -, -, -, -⟩ := seq_phragmen_run_properties I _ _ ℓf _ Q hrun
  have hW0 : 0 ≤ Wt := Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  -- the violation forces `α > 0`
  have hαpos : 0 < α * k * I.budget / n := by linarith
  have hα : 0 < α := by
    by_contra hα; push_neg at hα
    have : α * k * I.budget ≤ 0 := by
      have : 0 ≤ k * I.budget := by positivity
      nlinarith
    have := div_nonpos_of_nonpos_of_nonneg this hn.le
    linarith
  set s0 := (Wt + c) / k with hs0def
  have hs0 : k * s0 - Wt = c := by rw [hs0def, mul_div_cancel₀ _ (by linarith)]; ring
  have hs0nn : 0 ≤ s0 := by rw [hs0def]; positivity
  -- payments of the group on `P₀` only cover projects the group touches
  have hπN : ∑ i ∈ N', π i ≤ costSet I ((P₀.filter fun q => ∃ i ∈ N', q ∈ I.approvals i)) := by
    simp only [hπdef]
    rw [Finset.sum_comm]
    unfold costSet
    rw [← Finset.sum_filter_add_sum_filter_not P₀ (fun q => ∃ i ∈ N', q ∈ I.approvals i)]
    have hzero : ∑ q ∈ P₀.filter (fun q => ¬ ∃ i ∈ N', q ∈ I.approvals i), ∑ i ∈ N', y q i = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro i hi
      apply hyA
      intro hqi
      exact (Finset.mem_filter.mp hq).2 ⟨i, hi, hqi⟩
    rw [hzero, add_zero]
    apply Finset.sum_le_sum
    intro q hq
    rw [← hysum q (Finset.mem_filter.mp hq).1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hy0 q i
  have hsplitW : costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i)
      = costSet I (P₀.filter fun q => ∃ i ∈ N', q ∈ I.approvals i)
        + costSet I ((Q \ P₀).filter fun q => ∃ i ∈ N', q ∈ I.approvals i) := by
    unfold costSet
    rw [← Finset.sum_union]
    · congr 1; ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hqQ, ht⟩
        by_cases hq0 : q ∈ P₀
        · exact Or.inl ⟨hq0, ht⟩
        · exact Or.inr ⟨⟨hqQ, hq0⟩, ht⟩
      · rintro (⟨hq0, ht⟩ | ⟨⟨hqQ, _⟩, ht⟩)
        · exact ⟨hP0Q hq0, ht⟩
        · exact ⟨hqQ, ht⟩
    · rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
  set R := costSet I ((Q \ P₀).filter fun q => ∃ i ∈ N', q ∈ I.approvals i) with hRdef
  have hgl := PhragMixPJRAux.group_load I _ N' π P₀ ℓf Q hrun
  have hgl' : ∑ i ∈ N', ℓf i ≤ ∑ i ∈ N', π i + R :=
    le_trans hgl (le_of_eq (by congr 2; ext q; simp only [Finset.mem_filter, PhragMixPJRAux.touches]))
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun q _ => (I.cost_pos q).le
  have hsumπ : ∑ i, π i = costSet I P₀ := by
    simp only [hπdef]; rw [Finset.sum_comm]; unfold costSet
    exact Finset.sum_congr rfl hysum
  have hviol' : (Wt + c) * n ≤ α * k * I.budget := by
    have := (le_div_iff₀ hn).mp (by linarith [hviol] : Wt + c ≤ α * k * I.budget / n)
    linarith
  have hRW : R ≤ Wt := by rw [hWtdef, hsplitW]; linarith [show 0 ≤ costSet I ((P₀.filter fun q => ∃ i ∈ N', q ∈ I.approvals i)) from Finset.sum_nonneg fun q _ => (I.cost_pos q).le]
  have hH : ∑ i, π i + R + ((n : ℝ) - k) * s0 + c ≤ costSet I P₀ + α * I.budget := by
    rw [hsumπ]
    have e : R + ((n : ℝ) - k) * s0 + c ≤ (Wt + c) * n / k := by
      rw [hs0def]
      have : ((n : ℝ) - k) * ((Wt + c) / k) = (Wt + c) * n / k - (Wt + c) := by field_simp
      rw [this]; linarith
    have e2 : (Wt + c) * n / k ≤ α * I.budget := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hcB : c ≤ α * I.budget := by
    have h1 : c * n ≤ α * k * I.budget := by nlinarith
    have h2 : α * k * I.budget ≤ α * n * I.budget := by
      have := mul_le_mul_of_nonneg_left hkn (le_of_lt hα)
      nlinarith
    nlinarith
  have hpP0 : p ∉ P₀ := fun h => hpQ (hP0Q h)
  have hWt : ∑ i ∈ N', ℓf i ≤ Wt := by
    rw [hWtdef, hsplitW]; linarith
  exact PhragMixPJRAux.key I _ p N' hN' hsub π hπ Wt R s0 hs0 hs0nn hH π P₀ ℓf Q hrun
    ⟨hpP0, by linarith⟩ (fun i => by linarith [hπ i]) (by rw [hsumπ]) hWt hgl' hpQ
