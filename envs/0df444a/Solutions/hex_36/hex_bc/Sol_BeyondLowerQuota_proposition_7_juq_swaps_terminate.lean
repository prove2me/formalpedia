-- Prove2me | solution 1 for BeyondLowerQuota.proposition_7_juq_swaps_terminate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:41:59.675947+00:00
-- url     : https://prove2.me/submissions/35cc07ac-2bfc-4df8-95db-10d869325fe1

import Mathlib
import Definitions.hex_2e.hex_05.Def_BeyondLowerQuota_QuotaAxioms
open BeyondLowerQuota
namespace BLQ_P7
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
noncomputable def R (t : ℕ) : ℝ := ∑ s ∈ Finset.Icc 2 t, (1 / ((s : ℝ) - 1))
lemma R_succ (s : ℕ) (hs : 1 ≤ s) : R (s + 1) = R s + 1 / (s : ℝ) := by
  unfold R
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ s + 1)]
  congr 2
  push_cast; ring
lemma R_nonneg (t : ℕ) : 0 ≤ R t := by
  unfold R
  apply Finset.sum_nonneg
  intro s hs
  simp only [Finset.mem_Icc] at hs
  have : (2 : ℝ) ≤ s := by exact_mod_cast hs.1
  have : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  positivity
lemma R_le (t : ℕ) : R t ≤ (t : ℝ) := by
  unfold R
  calc ∑ s ∈ Finset.Icc 2 t, (1 / ((s : ℝ) - 1)) ≤ ∑ s ∈ Finset.Icc 2 t, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        simp only [Finset.mem_Icc] at hs
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs.1
        rw [div_le_one (by linarith)]
        linarith
    _ ≤ (t : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp only [nsmul_eq_mul, mul_one]
        exact_mod_cast (by omega)
namespace PE
variable (E : Election V C)
noncomputable def covSet (W : Finset C) : Finset V := Finset.univ.filter (fun i => 1 ≤ E.sat W i)
noncomputable def Rs (W : Finset C) : ℝ := ∑ i : V, R (E.sat W i)
noncomputable def P (W : Finset C) : ℝ :=
  ((Fintype.card V : ℝ) * Fintype.card C + 1) * ((covSet E W).card : ℝ) + Rs E W
lemma sat_le (W : Finset C) (i : V) : E.sat W i ≤ Fintype.card C := by
  unfold Election.sat
  exact (Finset.card_le_univ _)
lemma Rs_bounds (W : Finset C) :
    0 ≤ Rs E W ∧ Rs E W ≤ (Fintype.card V : ℝ) * Fintype.card C := by
  refine ⟨Finset.sum_nonneg (fun i _ => R_nonneg _), ?_⟩
  calc Rs E W ≤ ∑ _i : V, (Fintype.card C : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        exact (R_le _).trans (by exact_mod_cast sat_le E W i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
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
lemma quota_lt_card {N₁ N₂ : Finset V} (h : E.quota N₁ < E.quota N₂) : N₁.card < N₂.card := by
  by_contra hc; push Not at hc
  exact absurd (quota_mono E hc) (not_le.mpr h)
lemma juq_swap_increases (W : Finset C) (c d : C) (N' : Finset V)
    (hw : E.IsJUQWitness W c d N') : P E W < P E ((insert d W).erase c) := by
  obtain ⟨⟨hcW, hviol⟩, hdW, hN'sub, hN'ne, hN'⟩ := hw
  have hsw := sat_swap E W c d hcW hdW
  set W' := (insert d W).erase c with hW'
  have hqc_pos : 0 < E.candQuota c := quota_pos E _ (supporters_nonempty E c)
  have hceil1 : (1 : ℤ) ≤ ⌈E.candQuota c⌉ := Int.one_le_ceil_iff.mpr hqc_pos
  have hNc2 : ∀ i, c ∈ E.A i → 2 ≤ E.sat W i := by
    intro i hi
    have := hviol i ((mem_supporters E c i).2 hi)
    omega
  have hcov_sub : covSet E W ⊆ covSet E W' := by
    intro i hi
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h := hsw i
    by_cases hcA : c ∈ E.A i
    · have := hNc2 i hcA
      split_ifs at h <;> omega
    · split_ifs at h <;> omega
  have hcard_le : (covSet E W).card ≤ (covSet E W').card := Finset.card_le_card hcov_sub
  have hb := Rs_bounds E W
  have hb' := Rs_bounds E W'
  by_cases hunc : ∃ i ∈ E.supporters d, E.sat W i = 0
  · 
    obtain ⟨i, hi, hi0⟩ := hunc
    have hdA : d ∈ E.A i := (mem_supporters E d i).1 hi
    have hcA : c ∉ E.A i := fun h => by have := hNc2 i h; omega
    have hiW' : i ∈ covSet E W' := by
      simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hsw i; simp [hdA, hcA] at h; omega
    have hiW : i ∉ covSet E W := by simp [covSet, hi0]
    have hlt : (covSet E W).card < (covSet E W').card :=
      Finset.card_lt_card ⟨hcov_sub, fun h => hiW (h hiW')⟩
    have hlt' : ((covSet E W).card : ℝ) + 1 ≤ (covSet E W').card := by exact_mod_cast hlt
    unfold P
    have hM : (0 : ℝ) ≤ (Fintype.card V : ℝ) * Fintype.card C := by positivity
    nlinarith
  · push Not at hunc
    have hq'pos : 0 < E.quota N' := quota_pos E N' hN'ne
    have hex : ∃ j ∈ N', c ∉ E.A j := by
      by_contra hno
      push Not at hno
      obtain ⟨j, hj⟩ := hN'ne
      have hcj := hno j hj
      have hdj : d ∈ E.A j := (mem_supporters E d j).1 (hN'sub hj)
      have h1 := hN' j hj
      have h2 := hviol j ((mem_supporters E c j).2 hcj)
      have h3 := hsw j
      simp [hdj, hcj] at h3
      have hsub : N' ⊆ E.supporters c := fun x hx => (mem_supporters E c x).2 (hno x hx)
      have hq : E.quota N' ≤ E.candQuota c := quota_mono E (Finset.card_le_card hsub)
      have := Int.ceil_le_ceil hq
      omega
    set g : V → ℝ := fun i =>
      (if i ∈ N' \ E.supporters c then 1 / E.quota N' else 0) -
        (if i ∈ E.supporters c \ N' then 1 / E.candQuota c else 0) with hg
    have hdelta : ∀ i, g i ≤ R (E.sat W' i) - R (E.sat W i) := by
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
          have hs1 : 1 ≤ E.sat W i := Nat.one_le_iff_ne_zero.mpr (hunc i (hN'sub hiN'))
          have heq : E.sat W' i = E.sat W i + 1 := by simp [hdA, hcA] at h; omega
          rw [heq, R_succ _ hs1]
          have h1 := hN' i hiN'
          rw [heq] at h1
          have hlt : (E.sat W i : ℝ) < E.quota N' := by
            have : (E.sat W i : ℤ) < ⌈E.quota N'⌉ := by push_cast at h1; omega
            exact_mod_cast (Int.lt_ceil.mp this)
          have hs1' : (0 : ℝ) < E.sat W i := by exact_mod_cast hs1
          have : 1 / E.quota N' ≤ 1 / (E.sat W i : ℝ) := one_div_le_one_div_of_le hs1' hlt.le
          linarith
      · by_cases hcA : c ∈ E.A i
        · have hsc : i ∈ E.supporters c := (mem_supporters E c i).2 hcA
          simp only [hg, Finset.mem_sdiff, hiN', hsc, false_and, if_false, not_false_eq_true,
            and_self, if_true, zero_sub]
          by_cases hdA : d ∈ E.A i
          · have : E.sat W' i = E.sat W i := by simp [hdA, hcA] at h; omega
            rw [this, sub_self]
            have := hqc_pos; have : 0 < 1 / E.candQuota c := by positivity
            linarith
          · have hs2 := hNc2 i hcA
            have heq : E.sat W i = E.sat W' i + 1 := by simp [hdA, hcA] at h; omega
            rw [heq, R_succ _ (by omega)]
            have h2 := hviol i hsc
            have hge : E.candQuota c ≤ (E.sat W' i : ℝ) := by
              have : ⌈E.candQuota c⌉ ≤ (E.sat W' i : ℤ) := by rw [heq] at h2; push_cast at h2; omega
              exact Int.ceil_le.mp this
            have : 1 / (E.sat W' i : ℝ) ≤ 1 / E.candQuota c := one_div_le_one_div_of_le hqc_pos hge
            linarith
        · have hsc : i ∉ E.supporters c := fun h' => hcA ((mem_supporters E c i).1 h')
          simp only [hg, Finset.mem_sdiff, hiN', hsc, false_and, if_false, sub_zero]
          by_cases hdA : d ∈ E.A i
          · have hs1 : 1 ≤ E.sat W i := Nat.one_le_iff_ne_zero.mpr (hunc i ((mem_supporters E d i).2 hdA))
            have heq : E.sat W' i = E.sat W i + 1 := by simp [hdA, hcA] at h; omega
            rw [heq, R_succ _ hs1]
            have : (0 : ℝ) < E.sat W i := by exact_mod_cast hs1
            have : 0 ≤ 1 / (E.sat W i : ℝ) := by positivity
            linarith
          · have : E.sat W' i = E.sat W i := by simp [hdA, hcA] at h; omega
            rw [this, sub_self]
    have hstrict : ∃ j, g j < R (E.sat W' j) - R (E.sat W j) := by
      obtain ⟨j, hj, hcj⟩ := hex
      refine ⟨j, ?_⟩
      have hdA : d ∈ E.A j := (mem_supporters E d j).1 (hN'sub hj)
      have hsc : j ∉ E.supporters c := fun h' => hcj ((mem_supporters E c j).1 h')
      simp only [hg, Finset.mem_sdiff, hj, hsc, not_false_eq_true, and_self, if_true,
        false_and, if_false, sub_zero]
      have h := hsw j
      have hs1 : 1 ≤ E.sat W j := Nat.one_le_iff_ne_zero.mpr (hunc j (hN'sub hj))
      have heq : E.sat W' j = E.sat W j + 1 := by simp [hdA, hcj] at h; omega
      rw [heq, R_succ _ hs1]
      have h1 := hN' j hj
      rw [heq] at h1
      have hlt : (E.sat W j : ℝ) < E.quota N' := by
        have : (E.sat W j : ℤ) < ⌈E.quota N'⌉ := by push_cast at h1; omega
        exact_mod_cast (Int.lt_ceil.mp this)
      have hs1' : (0 : ℝ) < E.sat W j := by exact_mod_cast hs1
      have : 1 / E.quota N' < 1 / (E.sat W j : ℝ) := one_div_lt_one_div_of_lt hs1' hlt
      linarith
    have hsum_lt : ∑ i, g i < ∑ i, (R (E.sat W' i) - R (E.sat W i)) := by
      obtain ⟨j, hj⟩ := hstrict
      exact Finset.sum_lt_sum (fun i _ => hdelta i) ⟨j, Finset.mem_univ _, hj⟩
    have hg_nonneg : 0 ≤ ∑ i, g i := by
      simp only [hg, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      set a := (N' ∩ E.supporters c).card
      have e1 := Finset.card_sdiff_add_card_inter N' (E.supporters c)
      have e2 := Finset.card_sdiff_add_card_inter (E.supporters c) N'
      rw [Finset.inter_comm] at e2
      have hNc := supporters_nonempty E c
      have k1 := card_div_quota E N' hN'ne
      have k2 := card_div_quota E (E.supporters c) hNc
      unfold Election.candQuota
      set x := (N' \ E.supporters c).card
      set y := (E.supporters c \ N').card
      set p := N'.card
      set r := (E.supporters c).card
      have hq1 : 0 < E.quota N' := hq'pos
      have hq2 : 0 < E.quota (E.supporters c) := quota_pos E _ hNc
      have ex : (x : ℝ) = p - a := by have : x + a = p := e1; rw [← this]; push_cast; ring
      have ey : (y : ℝ) = r - a := by have : y + a = r := e2; rw [← this]; push_cast; ring
      have key : (x : ℝ) * (1 / E.quota N') - (y : ℝ) * (1 / E.quota (E.supporters c)) =
          (a : ℝ) * (1 / E.quota (E.supporters c) - 1 / E.quota N') := by
        rw [ex, ey]
        have k1' : (p : ℝ) * (1 / E.quota N') = (Fintype.card V : ℝ) / E.k := by
          rw [← k1]; ring
        have k2' : (r : ℝ) * (1 / E.quota (E.supporters c)) = (Fintype.card V : ℝ) / E.k := by
          rw [← k2]; ring
        linear_combination k1' - k2'
      rw [key]
      rcases Nat.eq_zero_or_pos a with ha | ha
      · rw [ha]; simp
      · 
        obtain ⟨j, hj⟩ := Finset.card_pos.mp ha
        obtain ⟨hjN', hjc⟩ := Finset.mem_inter.mp hj
        have hcA := (mem_supporters E c j).1 hjc
        have hdA : d ∈ E.A j := (mem_supporters E d j).1 (hN'sub hjN')
        have h1 := hN' j hjN'
        have h2 := hviol j hjc
        have h3 := hsw j
        simp [hdA, hcA] at h3
        have hc : ⌈E.candQuota c⌉ < ⌈E.quota N'⌉ := by omega
        have hlt : E.candQuota c < E.quota N' := by
          by_contra hh; push Not at hh
          exact absurd (Int.ceil_le_ceil hh) (not_le.mpr hc)
        unfold Election.candQuota at hlt
        have : 1 / E.quota N' < 1 / E.quota (E.supporters c) := one_div_lt_one_div_of_lt hq2 hlt
        have : (0 : ℝ) < a := by exact_mod_cast ha
        nlinarith
    have hRs : Rs E W < Rs E W' := by
      unfold Rs
      have : ∑ i, (R (E.sat W' i) - R (E.sat W i)) = ∑ i, R (E.sat W' i) - ∑ i, R (E.sat W i) :=
        Finset.sum_sub_distrib _ _
      linarith
    unfold P
    have : ((covSet E W).card : ℝ) ≤ (covSet E W').card := by exact_mod_cast hcard_le
    have hM : (0 : ℝ) ≤ (Fintype.card V : ℝ) * Fintype.card C + 1 := by positivity
    nlinarith
end PE
end BLQ_P7
open BLQ_P7 BLQ_P7.PE
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) :
    ¬ ∃ Ws : ℕ → Finset C, ∀ t, E.JUQSwap (Ws t) (Ws (t + 1)) := by
  rintro ⟨Ws, hWs⟩
  have hmono : StrictMono (fun t => P E (Ws t)) := by
    apply strictMono_nat_of_lt_succ
    intro t
    obtain ⟨c, d, N', hw, heq⟩ := hWs t
    show P E (Ws t) < P E (Ws (t + 1))
    rw [heq]
    exact juq_swap_increases E (Ws t) c d N' hw
  have hinj : Function.Injective Ws := fun a b h => hmono.injective (by simp only [h])
  exact not_injective_infinite_finite Ws hinj
