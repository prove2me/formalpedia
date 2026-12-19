-- Prove2me | solution 1 for AutobidInapprox.seq_single_minded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:06:48.170859+00:00
-- url     : https://prove2.me/submissions/247a4644-68b1-4a20-acf6-b6e9a0c69322

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j)
    (hsm : ∀ i, ∃ j0, ∀ j, j ≠ j0 → I.val i j = 0) (T : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) :
    I.optAllocWelfare ≤ I.seqWelfare T x + (Fintype.card N : ℝ) * β := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hho0 : ∀ mm i j, 0 ≤ I.highestOther mm i j := fun mm i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i', fun i'' => hi' i'' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  choose jw hjw using hsm
  set V : ℝ := ∑ j, I.val (istar j) j with hV
  have hopt : I.optAllocWelfare ≤ V := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (istar j) j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
        _ = I.val (istar j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- loss terms
  set ℓ : ℕ → N → S → ℝ := fun t w j => x t w j * (I.val (istar j) j - I.val w j) with hℓ
  -- items other than the valued one cause no loss
  have hother : ∀ t ∈ Finset.Icc 1 T, ∀ w j, j ≠ jw w → ℓ t w j ≤ 0 := by
    intro t ht w j hj
    obtain ⟨hm, hx, htop, -⟩ := hauc t ht
    simp only [hℓ, hjw w j hj, sub_zero]
    rcases (hx w j).1.lt_or_eq with hpos | h0
    · have h1 := htop w j hpos (istar j)
      unfold Instance.bid at h1
      rw [hjw w j hj, mul_zero] at h1
      have : I.val (istar j) j ≤ 0 := by nlinarith [(hm (istar j)).1, hv (istar j) j]
      nlinarith [(hx w j).1]
    · rw [← h0, zero_mul]
  -- the valued item: loss at most the overpayment
  have hown : ∀ t ∈ Finset.Icc 1 T, ∀ w, w ≠ istar (jw w) →
      ℓ t w (jw w) ≤ x t w (jw w) * I.highestOther (m t) w (jw w) - x t w (jw w) * I.val w (jw w) := by
    intro t ht w hw
    obtain ⟨hm, hx, -, -⟩ := hauc t ht
    have hb : I.bid (m t) (istar (jw w)) (jw w) ≤ I.highestOther (m t) w (jw w) :=
      (Finset.le_fold_max _).2 (Or.inr ⟨istar (jw w), Finset.mem_erase.2 ⟨fun h => hw h.symm,
        Finset.mem_univ _⟩, le_rfl⟩)
    have hbv : I.val (istar (jw w)) (jw w) ≤ I.bid (m t) (istar (jw w)) (jw w) := by
      unfold Instance.bid; nlinarith [(hm (istar (jw w))).1, hv (istar (jw w)) (jw w)]
    simp only [hℓ]
    nlinarith [mul_le_mul_of_nonneg_left (hbv.trans hb) (hx w (jw w)).1]
  have hstarw : ∀ t w, w = istar (jw w) → ℓ t w (jw w) = 0 := by
    intro t w hw; simp only [hℓ]; rw [← hw]; ring
  -- per bidder: total loss ≤ T β
  have hbidder : ∀ w, ∑ t ∈ Finset.Icc 1 T, ∑ j, ℓ t w j ≤ (T : ℝ) * β := by
    intro w
    by_cases hw : w = istar (jw w)
    · have : ∑ t ∈ Finset.Icc 1 T, ∑ j, ℓ t w j ≤ 0 := by
        apply Finset.sum_nonpos; intro t ht
        apply Finset.sum_nonpos; intro j _
        by_cases hj : j = jw w
        · rw [hj, hstarw t w hw]
        · exact hother t ht w j hj
      nlinarith
    · have hRoS : ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.highestOther (m t) w j -
          ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.val w j ≤ (T : ℝ) * β := by
        have h := hros w
        have e1 : (T : ℝ) * (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.val w j) =
            ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.val w j := by field_simp
        have e2 : (T : ℝ) * (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j *
            I.highestOther (m t) w j - β) =
            ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.highestOther (m t) w j - T * β := by
          field_simp
        have := mul_le_mul_of_nonneg_left (ge_iff_le.mp h) hTpos.le
        linarith
      have hterm : ∀ t ∈ Finset.Icc 1 T, ∀ j, ℓ t w j ≤
          x t w j * I.highestOther (m t) w j - x t w j * I.val w j := by
        intro t ht j
        by_cases hj : j = jw w
        · rw [hj]; exact hown t ht w hw
        · have h1 := hother t ht w j hj
          obtain ⟨-, hx, -, -⟩ := hauc t ht
          rw [hjw w j hj, mul_zero, sub_zero]
          exact h1.trans (mul_nonneg (hx w j).1 (hho0 _ _ _))
      have hsum : ∑ t ∈ Finset.Icc 1 T, ∑ j, ℓ t w j ≤
          ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.highestOther (m t) w j -
          ∑ t ∈ Finset.Icc 1 T, ∑ j, x t w j * I.val w j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ => hterm t ht j
      linarith
  -- total loss
  set W : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j with hW
  have hseqW : I.seqWelfare T x = (1 / (T : ℝ)) * W := rfl
  have hloss : (T : ℝ) * V - W = ∑ w, ∑ t ∈ Finset.Icc 1 T, ∑ j, ℓ t w j := by
    have hTV : (T : ℝ) * V = ∑ t ∈ Finset.Icc 1 T, ∑ w, ∑ j, x t w j * I.val (istar j) j := by
      have : ∀ t ∈ Finset.Icc 1 T, ∑ w, ∑ j, x t w j * I.val (istar j) j = V := by
        intro t ht
        obtain ⟨-, -, -, hfull⟩ := hauc t ht
        rw [Finset.sum_comm, hV]
        exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hfull j, one_mul]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    rw [hTV, hW, ← Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hℓ]; ring
  have htot : (T : ℝ) * V - W ≤ (Fintype.card N : ℝ) * ((T : ℝ) * β) := by
    rw [hloss]
    calc ∑ w, ∑ t ∈ Finset.Icc 1 T, ∑ j, ℓ t w j ≤ ∑ w : N, (T : ℝ) * β :=
          Finset.sum_le_sum fun w _ => hbidder w
      _ = (Fintype.card N : ℝ) * ((T : ℝ) * β) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hseqW]
  have : V ≤ 1 / (T : ℝ) * W + (Fintype.card N : ℝ) * β := by
    have e : 1 / (T : ℝ) * W + (Fintype.card N : ℝ) * β =
        (W + (Fintype.card N : ℝ) * ((T : ℝ) * β)) / T := by field_simp
    rw [e, le_div_iff₀ hTpos]
    linarith
  linarith
