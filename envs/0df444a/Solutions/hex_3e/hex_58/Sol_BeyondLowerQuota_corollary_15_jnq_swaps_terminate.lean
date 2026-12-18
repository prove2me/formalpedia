-- Prove2me | solution 1 for BeyondLowerQuota.corollary_15_jnq_swaps_terminate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:43:49.978646+00:00
-- url     : https://prove2.me/submissions/345f2e3d-4d9b-4d53-b638-a031a47e11f7

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
open BeyondLowerQuota
namespace BLQ_C15
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
noncomputable def S (t : ℕ) : ℝ := ∑ s ∈ Finset.Icc 1 t, (1 / (2 * (s : ℝ) - 1))
lemma S_succ (s : ℕ) : S (s + 1) = S s + 1 / (2 * (s : ℝ) + 1) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
  congr 2
  push_cast; ring
namespace PE
variable (E : Election V C)
noncomputable def P (W : Finset C) : ℝ := ∑ i : V, S (E.sat W i)
lemma sat_swap (W : Finset C) (c d : C) (hc : c ∈ W) (hd : d ∉ W) (i : V) :
    (E.sat ((insert d W).erase c) i : ℤ) =
      E.sat W i + (if d ∈ E.A i then 1 else 0) - (if c ∈ E.A i then 1 else 0) := by
  have hcd : c ≠ d := fun h => hd (h ▸ hc)
  unfold Election.sat
  have e1 : (insert d W).erase c = insert d (W.erase c) := by
    rw [Finset.erase_insert_of_ne hcd.symm]
  rw [e1]
  have hd' : d ∉ E.A i ∩ W.erase c := by
    intro h; exact hd (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).2)
  have e2 : E.A i ∩ W.erase c = (E.A i ∩ W).erase c := by
    ext x; simp [Finset.mem_erase, Finset.mem_inter]; tauto
  by_cases hdA : d ∈ E.A i
  · rw [Finset.inter_insert_of_mem hdA, Finset.card_insert_of_notMem hd', e2]
    by_cases hcA : c ∈ E.A i
    · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hcA, hc⟩)]
      have : 1 ≤ (E.A i ∩ W).card := Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hcA, hc⟩⟩
      simp [hdA, hcA]; omega
    · rw [Finset.erase_eq_of_notMem (fun h => hcA (Finset.mem_inter.mp h).1)]
      simp [hdA, hcA]
  · rw [Finset.inter_insert_of_notMem hdA, e2]
    by_cases hcA : c ∈ E.A i
    · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hcA, hc⟩)]
      have : 1 ≤ (E.A i ∩ W).card := Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hcA, hc⟩⟩
      simp [hdA, hcA]; omega
    · rw [Finset.erase_eq_of_notMem (fun h => hcA (Finset.mem_inter.mp h).1)]
      simp [hdA, hcA]
lemma mem_supporters (c : C) (i : V) : i ∈ E.supporters c ↔ c ∈ E.A i := by
  simp [Election.supporters]
lemma card_V_pos (E' : Election V C) : 0 < Fintype.card V := by
  have hC : 0 < Fintype.card C := lt_of_lt_of_le E'.one_le_k E'.k_le_card
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp hC
  obtain ⟨i, -⟩ := E'.supported c
  exact Fintype.card_pos_iff.mpr ⟨i⟩
lemma quota_pos (N' : Finset V) (h : N'.Nonempty) : 0 < E.quota N' := by
  unfold Election.quota
  have hk : (0 : ℝ) < E.k := by exact_mod_cast E.one_le_k
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_V_pos E
  have hc : (0 : ℝ) < N'.card := by exact_mod_cast h.card_pos
  positivity
lemma supporters_nonempty (c : C) : (E.supporters c).Nonempty := by
  obtain ⟨i, hi⟩ := E.supported c
  exact ⟨i, (mem_supporters E c i).2 hi⟩
lemma card_div_quota (N' : Finset V) (h : N'.Nonempty) :
    (N'.card : ℝ) / E.quota N' = (Fintype.card V : ℝ) / E.k := by
  unfold Election.quota
  have hk : (0 : ℝ) < E.k := by exact_mod_cast E.one_le_k
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast card_V_pos E
  have hc : (0 : ℝ) < N'.card := by exact_mod_cast h.card_pos
  field_simp
lemma quota_mono {N₁ N₂ : Finset V} (h : N₁.card ≤ N₂.card) : E.quota N₁ ≤ E.quota N₂ := by
  unfold Election.quota
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  have : (N₁.card : ℝ) ≤ N₂.card := by exact_mod_cast h
  have hk : (0 : ℝ) ≤ E.k := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hk) hn
lemma jnq_swap_increases (W : Finset C) (c d : C) (N' : Finset V)
    (hw : E.IsJNQWitness W c d N') : P E W < P E ((insert d W).erase c) := by
  obtain ⟨hcW, hdW, hN'sub, hN'ne, hNc, hN'⟩ := hw
  have hsw := sat_swap E W c d hcW hdW
  set W' := (insert d W).erase c with hW'
  have hqc_pos : 0 < E.candQuota c := quota_pos E _ (supporters_nonempty E c)
  have hq'pos : 0 < E.quota N' := quota_pos E N' hN'ne
  set g : V → ℝ := fun i =>
    (if i ∈ N' \ E.supporters c then 1 / (2 * E.quota N') else 0) -
      (if i ∈ E.supporters c \ N' then 1 / (2 * E.candQuota c) else 0) with hg
  have key_in : ∀ i, i ∈ N' → c ∉ E.A i →
      1 / (2 * E.quota N') < S (E.sat W' i) - S (E.sat W i) := by
    intro i hiN' hcA
    have hdA : d ∈ E.A i := (mem_supporters E d i).1 (hN'sub hiN')
    have h := hsw i
    have heq : E.sat W' i = E.sat W i + 1 := by simp [hdA, hcA] at h; omega
    rw [heq, S_succ]
    have h1 := hN' i hiN'
    simp only [hcA, not_false_eq_true, if_true, mul_one] at h1
    have hs0 : (0 : ℝ) ≤ E.sat W i := by positivity
    have : 2 * (E.sat W i : ℝ) + 1 < 2 * E.quota N' := by linarith
    have : 1 / (2 * E.quota N') < 1 / (2 * (E.sat W i : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) this
    linarith
  have hdelta : ∀ i, g i ≤ S (E.sat W' i) - S (E.sat W i) := by
    intro i
    have h := hsw i
    by_cases hiN' : i ∈ N'
    · have hdA : d ∈ E.A i := (mem_supporters E d i).1 (hN'sub hiN')
      by_cases hcA : c ∈ E.A i
      · have hsc : i ∈ E.supporters c := (mem_supporters E c i).2 hcA
        simp [hg, hiN', hsc]
        have : E.sat W' i = E.sat W i := by simp [hdA, hcA] at h; omega
        rw [this]
      · have hsc : i ∉ E.supporters c := fun h' => hcA ((mem_supporters E c i).1 h')
        simp only [hg, Finset.mem_sdiff, hiN', hsc, not_false_eq_true, and_self, if_true,
          false_and, if_false, sub_zero]
        exact (key_in i hiN' hcA).le
    · by_cases hcA : c ∈ E.A i
      · have hsc : i ∈ E.supporters c := (mem_supporters E c i).2 hcA
        simp only [hg, Finset.mem_sdiff, hiN', hsc, false_and, if_false, not_false_eq_true,
          and_self, if_true, zero_sub]
        by_cases hdA : d ∈ E.A i
        · have : E.sat W' i = E.sat W i := by simp [hdA, hcA] at h; omega
          rw [this, sub_self]
          have : 0 < 1 / (2 * E.candQuota c) := by positivity
          linarith
        · have h2 := hNc i hsc
          simp only [hdA, not_false_eq_true, if_true, mul_one] at h2
          have hs1 : 1 ≤ E.sat W i := by
            by_contra hh; push Not at hh
            have : E.sat W i = 0 := by omega
            rw [this] at h2; push_cast at h2; linarith
          have heq : E.sat W i = E.sat W' i + 1 := by simp [hdA, hcA] at h; omega
          rw [heq, S_succ]
          rw [heq] at h2; push_cast at h2
          have : 2 * E.candQuota c < 2 * (E.sat W' i : ℝ) + 1 := by linarith
          have : 1 / (2 * (E.sat W' i : ℝ) + 1) < 1 / (2 * E.candQuota c) :=
            one_div_lt_one_div_of_lt (by positivity) this
          linarith
      · have hsc : i ∉ E.supporters c := fun h' => hcA ((mem_supporters E c i).1 h')
        simp only [hg, Finset.mem_sdiff, hiN', hsc, false_and, if_false, sub_zero]
        by_cases hdA : d ∈ E.A i
        · have heq : E.sat W' i = E.sat W i + 1 := by simp [hdA, hcA] at h; omega
          rw [heq, S_succ]
          have : 0 ≤ 1 / (2 * (E.sat W i : ℝ) + 1) := by positivity
          linarith
        · have : E.sat W' i = E.sat W i := by simp [hdA, hcA] at h; omega
          rw [this, sub_self]
  have hgsum : ∑ i, g i = ((N' ∩ E.supporters c).card : ℝ) *
      (1 / (2 * E.candQuota c) - 1 / (2 * E.quota N')) := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    have e1 := Finset.card_sdiff_add_card_inter N' (E.supporters c)
    have e2 := Finset.card_sdiff_add_card_inter (E.supporters c) N'
    rw [Finset.inter_comm] at e2
    have hNc' := supporters_nonempty E c
    have k1 := card_div_quota E N' hN'ne
    have k2 := card_div_quota E (E.supporters c) hNc'
    unfold Election.candQuota
    unfold Election.candQuota at hqc_pos
    set a := (N' ∩ E.supporters c).card
    set x := (N' \ E.supporters c).card
    set y := (E.supporters c \ N').card
    set p := N'.card
    set r := (E.supporters c).card
    have ex : (x : ℝ) = p - a := by have : x + a = p := e1; rw [← this]; push_cast; ring
    have ey : (y : ℝ) = r - a := by have : y + a = r := e2; rw [← this]; push_cast; ring
    rw [ex, ey]
    have k1' : (p : ℝ) * (1 / (2 * E.quota N')) = (Fintype.card V : ℝ) / E.k / 2 := by
      rw [← k1]; field_simp
    have k2' : (r : ℝ) * (1 / (2 * E.quota (E.supporters c))) = (Fintype.card V : ℝ) / E.k / 2 := by
      rw [← k2]; field_simp
    linear_combination k1' - k2'
  have hsum_le : ∑ i, g i ≤ ∑ i, (S (E.sat W' i) - S (E.sat W i)) :=
    Finset.sum_le_sum (fun i _ => hdelta i)
  have hP : P E W' - P E W = ∑ i, (S (E.sat W' i) - S (E.sat W i)) := by
    unfold P; rw [Finset.sum_sub_distrib]
  by_cases hex : ∃ j ∈ N', c ∉ E.A j
  · obtain ⟨j, hj, hcj⟩ := hex
    have hsum_lt : ∑ i, g i < ∑ i, (S (E.sat W' i) - S (E.sat W i)) := by
      refine Finset.sum_lt_sum (fun i _ => hdelta i) ⟨j, Finset.mem_univ _, ?_⟩
      have hsc : j ∉ E.supporters c := fun h' => hcj ((mem_supporters E c j).1 h')
      simp only [hg, Finset.mem_sdiff, hj, hsc, not_false_eq_true, and_self, if_true,
        false_and, if_false, sub_zero]
      exact key_in j hj hcj
    have hg0 : 0 ≤ ∑ i, g i := by
      rw [hgsum]
      rcases Nat.eq_zero_or_pos (N' ∩ E.supporters c).card with ha | ha
      · rw [ha]; simp
      · obtain ⟨j', hj'⟩ := Finset.card_pos.mp ha
        obtain ⟨hjN', hjc⟩ := Finset.mem_inter.mp hj'
        have hcA := (mem_supporters E c j').1 hjc
        have hdA : d ∈ E.A j' := (mem_supporters E d j').1 (hN'sub hjN')
        have h1 := hN' j' hjN'
        have h2 := hNc j' hjc
        simp [hcA, hdA] at h1 h2
        have hlt : E.candQuota c < E.quota N' := by linarith
        have : 1 / (2 * E.quota N') < 1 / (2 * E.candQuota c) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have : (0 : ℝ) < (N' ∩ E.supporters c).card := by exact_mod_cast ha
        nlinarith
    linarith
  · push Not at hex
    obtain ⟨j', hjN'⟩ := hN'ne
    have hcA := hex j' hjN'
    have hjc : j' ∈ E.supporters c := (mem_supporters E c j').2 hcA
    have hdA : d ∈ E.A j' := (mem_supporters E d j').1 (hN'sub hjN')
    have h1 := hN' j' hjN'
    have h2 := hNc j' hjc
    simp [hcA, hdA] at h1 h2
    have hlt : E.candQuota c < E.quota N' := by linarith
    have ha : 0 < (N' ∩ E.supporters c).card :=
      Finset.card_pos.mpr ⟨j', Finset.mem_inter.mpr ⟨hjN', hjc⟩⟩
    have hg0 : 0 < ∑ i, g i := by
      rw [hgsum]
      have : 1 / (2 * E.quota N') < 1 / (2 * E.candQuota c) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have : (0 : ℝ) < (N' ∩ E.supporters c).card := by exact_mod_cast ha
      nlinarith
    linarith
end PE
end BLQ_C15
open BLQ_C15 BLQ_C15.PE
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) :
    ¬ ∃ Ws : ℕ → Finset C, ∀ t, E.JNQSwap (Ws t) (Ws (t + 1)) := by
  rintro ⟨Ws, hWs⟩
  have hmono : StrictMono (fun t => P E (Ws t)) := by
    apply strictMono_nat_of_lt_succ
    intro t
    obtain ⟨c, d, N', hw, heq⟩ := hWs t
    show P E (Ws t) < P E (Ws (t + 1))
    rw [heq]
    exact jnq_swap_increases E (Ws t) c d N' hw
  have hinj : Function.Injective Ws := fun a b h => hmono.injective (by simp only [h])
  exact not_injective_infinite_finite Ws hinj
