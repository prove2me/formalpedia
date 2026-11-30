-- Prove2me | solution 1 for LipStableCA.claim_4_13
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:58:36.128935+00:00
-- url     : https://prove2.me/submissions/42135950-3c56-4d30-a18f-d06962759f35

import Definitions.hex_e0.hex_c9.Def_LipStableCA_hardProfile
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace LipStableCA

/-- **Claim 4.13.** Afshinmehr, Koutsoupias, *Lipschitz Stable Combinatorial Auctions*, STOC 2027 submission (manuscript sha256 c5e4c53f…), p.18. **Formalization Note.** the hypothesis `32 ≤ m` and the definitions `pairCount`, `codeLength`: the claim is stated in the setting of the family of p.18. -/
theorem _root_.solution {m : ℕ} (hm : 32 ≤ m) : ∃ z : CodeMap m, IsCodeMap z  := by
  classical
  set k := LipStableCA.pairCount m with hk
  set L := LipStableCA.codeLength m with hL
  have k16 : 16 ≤ k := by rw [hk]; unfold LipStableCA.pairCount; omega
  -- volume of the Hamming ball of radius k/4
  set ball : (Fin k → Bool) → Finset (Fin k → Bool) := fun w => Finset.univ.filter (fun v => 4 * hammingDist w v ≤ k) with hball
  have gap : LipStableCA.entropyGap = 1 - (-(1/4) * Real.logb 2 (1/4) - (3/4) * Real.logb 2 (3/4)) := rfl
  set H : ℝ := -(1/4) * Real.logb 2 (1/4) - (3/4) * Real.logb 2 (3/4) with hH
  have vol : ∀ w, ((ball w).card : ℝ) ≤ (2:ℝ) ^ ((k:ℝ) * H) := by
    intro w
    -- weight each word by (1/4)^d (3/4)^(k-d)
    set wt : (Fin k → Bool) → ℝ := fun v => ∏ i, (if w i = v i then (3/4 : ℝ) else 1/4) with hwt
    have tot : ∑ v, wt v = 1 := by
      rw [hwt, ← Fintype.prod_sum (fun i b => if w i = b then (3/4:ℝ) else 1/4)]
      refine Finset.prod_eq_one (fun i _ => ?_)
      rw [Fintype.sum_bool]
      cases w i <;> norm_num
    have val : ∀ v, wt v = (1/4:ℝ) ^ (hammingDist w v) * (3/4:ℝ) ^ (k - hammingDist w v) := by
      intro v
      have e : ∀ i, (if w i = v i then (3/4 : ℝ) else 1/4) = if w i ≠ v i then (1/4:ℝ) else 3/4 := by
        intro i; by_cases h : w i = v i <;> simp [h]
      simp only [hwt, e]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have c : (Finset.univ.filter (fun i => ¬ w i ≠ v i)).card = k - hammingDist w v := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun i => w i ≠ v i)
        rw [Finset.card_univ, Fintype.card_fin] at this
        unfold hammingDist
        omega
      rw [c]; rfl
    have low : ∀ v ∈ ball w, (2:ℝ) ^ (-((k:ℝ) * H)) ≤ wt v := by
      intro v hv
      have d4 : 4 * hammingDist w v ≤ k := (Finset.mem_filter.1 hv).2
      have dk : hammingDist w v ≤ k := by omega
      rw [val]
      set d := hammingDist w v with hd
      have pos : (0:ℝ) < (1/4:ℝ) ^ d * (3/4:ℝ) ^ (k - d) := by positivity
      rw [← Real.rpow_logb two_pos (by norm_num) pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Nat.cast_sub dk]
      have mono : Real.logb 2 (1/4) ≤ Real.logb 2 (3/4) :=
        (Real.logb_le_logb one_lt_two (by norm_num) (by norm_num)).2 (by norm_num)
      have d4' : (d:ℝ) ≤ (k:ℝ)/4 := by
        have : ((4*d : ℕ):ℝ) ≤ k := by exact_mod_cast d4
        push_cast at this; linarith
      have := mul_le_mul_of_nonneg_right d4' (sub_nonneg.2 mono)
      rw [hH]; nlinarith [this]
    have s : ((ball w).card : ℝ) * (2:ℝ) ^ (-((k:ℝ) * H)) ≤ 1 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, ← tot]
      refine (Finset.sum_le_sum low).trans (Finset.sum_le_univ_sum_of_nonneg (fun v => ?_))
      rw [val]; positivity
    rwa [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos two_pos _)] at s
  have gap0 : 0 ≤ LipStableCA.entropyGap := by
    have h := vol (fun _ => false)
    have : (ball (fun _ => false)).card ≤ 2^k := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [gap]
    have H1 : H ≤ 1 := by
      -- binary entropy is at most one
      have a : Real.logb 2 (1/4) = -2 := by
        rw [show (1/4:ℝ) = (2:ℝ)^(-2:ℝ) by rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num,
          Real.logb_rpow two_pos (by norm_num)]
      have b : -(1/2:ℝ) ≤ Real.logb 2 (3/4) := by
        rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num), Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
        rw [inv_le_comm₀ (Real.sqrt_pos.2 two_pos) (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      rw [hH, a]; linarith
    linarith
  have Lk : (L:ℝ) ≤ (k:ℝ) * (1 - H) := by
    have : (L:ℝ) ≤ LipStableCA.entropyGap * (k:ℝ) := Nat.floor_le (mul_nonneg gap0 (Nat.cast_nonneg _))
    rw [gap] at this; linarith
  -- greedy construction
  have greedy : ∀ t : ℕ, t ≤ 2^L → ∃ C : Finset (Fin k → Bool), C.card = t ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → k < 4 * hammingDist a b := by
    intro t
    induction t with
    | zero => intro _; exact ⟨∅, rfl, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨C, hC, hd⟩ := ih (by omega)
      have : ∃ v, v ∉ C.biUnion ball := by
        by_contra hc
        push Not at hc
        have univ : Finset.univ ⊆ C.biUnion ball := fun v _ => hc v
        have c1 := Finset.card_le_card univ
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at c1
        have c2 : ((C.biUnion ball).card : ℝ) ≤ (t:ℝ) * (2:ℝ) ^ ((k:ℝ) * H) := by
          have h1 : ((C.biUnion ball).card : ℝ) ≤ ∑ w ∈ C, ((ball w).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          refine h1.trans ((Finset.sum_le_sum (fun w _ => vol w)).trans (le_of_eq ?_))
          rw [Finset.sum_const, nsmul_eq_mul, hC]
        have tlt : (t:ℝ) < (2:ℝ) ^ (L:ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast (by omega : t < 2^L)
        have c3 : (t:ℝ) * (2:ℝ) ^ ((k:ℝ) * H) < (2:ℝ) ^ (k:ℝ) := by
          refine lt_of_lt_of_le (mul_lt_mul_of_pos_right tlt (Real.rpow_pos_of_pos two_pos _)) ?_
          rw [← Real.rpow_add two_pos]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have c4 : (2:ℝ) ^ (k:ℝ) ≤ ((C.biUnion ball).card : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast c1
        linarith
      obtain ⟨v, hv⟩ := this
      have far : ∀ a ∈ C, k < 4 * hammingDist a v := by
        intro a ha
        by_contra h
        exact hv (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩⟩)
      have vC : v ∉ C := by
        intro h
        have := far v h
        rw [hammingDist_self] at this
        omega
      refine ⟨insert v C, by rw [Finset.card_insert_of_notMem vC, hC], fun a ha b hb ab => ?_⟩
      rcases Finset.mem_insert.1 ha with h1 | h1 <;> rcases Finset.mem_insert.1 hb with h2 | h2
      · exact absurd (h1.trans h2.symm) ab
      · rw [h1, hammingDist_comm]; exact far b h2
      · rw [h2]; exact far a h1
      · exact hd a h1 b h2 ab
  obtain ⟨C, hC, hd⟩ := greedy (2^L) le_rfl
  have card : Fintype.card (LipStableCA.Code m) = C.card := by
    rw [hC]
    show Fintype.card (Fin L → Bool) = 2^L
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  set e := (Fintype.equivFinOfCardEq card).trans C.equivFin.symm with he
  refine ⟨fun b => (e b).1, fun b b' hb => ?_⟩
  have ne : (e b).1 ≠ (e b').1 := fun h => hb (e.injective (Subtype.ext h))
  have := hd _ (e b).2 _ (e b').2 ne
  have r : ((k:ℕ):ℝ) < ((4 * hammingDist (e b).1 (e b').1 : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at r
  show (k:ℝ)/4 < _
  have goal : (k:ℝ)/4 < (hammingDist (e b).1 (e b').1 : ℝ) := by linarith
  exact goal


end LipStableCA

