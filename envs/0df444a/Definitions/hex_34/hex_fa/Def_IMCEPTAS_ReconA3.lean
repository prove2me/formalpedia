-- Prove2me | Definitions.hex_34.hex_fa.Def_IMCEPTAS_ReconA3
-- name    : IMCEPTAS_ReconA3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:21:38.736978+00:00
-- url     : https://prove2.me/theorems/34fa6f89-7749-5328-8552-24d1c63d5b5a
-- title:
--   EPTAS for interval Max-Cut: reconstruction Ib
-- statement:
--   Reconstruction for the program of Theorem 1.1, part 1: the arithmetic of allowed counts and table indices used to read the tables (digits of $D_g$, congruence of table entries under agreement of the boundary vectors, bounds), the summation procedure, and the **argmax** procedure that returns a best finite entry $t^\ast$ of the root table.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_12.hex_7a.Def_IMCEPTAS_ReconA2

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F6

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

def tailN : Stmt :=
  forL 21 (k 0) (v 17 +' k 1) (.ite (v 10 =' k 0) chk .skip) ;;
  .set 0 (v 10)

set_option maxHeartbeats 1000000 in
theorem tailN_run (lim : Limits) (P : Program) (d : ℕ) (σ : State) (n K : ℕ)
    (z t ys lc u0 r0 u1 r1 : ℤ) (W0 W1 a0 a1 c2 : ℕ)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h6 : σ.loc 6 = z) (h7 : σ.loc 7 = t)
    (h8 : σ.loc 8 = ys) (h9 : σ.loc 9 = lc) (h10 : σ.loc 10 = 0) (h13 : σ.loc 13 = u0)
    (h14 : σ.loc 14 = r0) (h15 : σ.loc 15 = u1) (h16 : σ.loc 16 = r1) (h17 : σ.loc 17 = W0)
    (h18 : σ.loc 18 = W1) (h19 : σ.loc 19 = a0) (h20 : σ.loc 20 = a1)
    (h25 : σ.loc 25 = c2)
    (hw : 2 ^ 20 * ((n : ℤ) + 1) ^ 4 + 4 * (lim.space : ℤ) ≤ lim.word)
    (bt : 0 ≤ t ∧ t ≤ n) (bys : 0 ≤ ys ∧ ys ≤ ((n : ℤ) + 1) ^ 2)
    (bW0 : W0 ≤ n) (bW1 : W1 ≤ n) (blc : 0 ≤ lc ∧ lc ≤ 5 * ((n : ℤ) + 1) ^ 4)
    (bu0 : 0 ≤ u0 ∧ u0 ≤ ((n : ℤ) + 1) ^ 2) (br0 : 0 ≤ r0 ∧ r0 ≤ ((n : ℤ) + 1) ^ 2)
    (bu1 : 0 ≤ u1 ∧ u1 ≤ ((n : ℤ) + 1) ^ 2) (br1 : 0 ≤ r1 ∧ r1 ≤ ((n : ℤ) + 1) ^ 2)
    (ha0 : a0 + W0 < lim.space) (ha1 : a1 + W1 < lim.space)
    (be0 : ∀ j ≤ W0, -1 ≤ σ.mem (a0 + j) ∧ σ.mem (a0 + j) ≤ ((n : ℤ) + 1) ^ 3)
    (be1 : ∀ t1 ≤ W1, -1 ≤ σ.mem (a1 + t1) ∧ σ.mem (a1 + t1) ≤ ((n : ℤ) + 1) ^ 3)
    (hts : cb n K 7 + c2 + 1 < lim.space) :
    Ends lim P d tailN σ (250 * (W0 + 1) + 50) (fun σ' =>
      (∀ a, a ≠ cb n K 7 + c2 → a ≠ cb n K 7 + c2 + 1 → σ'.mem a = σ.mem a) ∧
      ((σ'.loc 0 = 1 ∧ ∃ j t1 : ℕ, j ≤ W0 ∧ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1 ∧
          σ'.mem (cb n K 7 + c2) = j ∧ σ'.mem (cb n K 7 + c2 + 1) = t1) ∨
       (σ'.loc 0 = 0 ∧ ∀ j ≤ W0, ∀ t1 : ℕ, ¬ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j t1))) := by
  obtain ⟨hN1, hN2, hN3⟩ := pow4_ge n
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hspw : (lim.space : ℤ) ≤ lim.word := by linarith
  have hq0 : (0 : ℤ) ≤ ((n : ℤ) + 1) ^ 4 := by positivity
  have hW0z : (W0 : ℤ) ≤ n := by exact_mod_cast bW0
  have hW0w : (W0 : ℤ) + 1 ≤ lim.word := by linarith
  set A := cb n K 7 + c2 with hA
  unfold tailN
  refine Ends.forB (B := 210) 0 (W0 + 1)
    (fun j τ => (∀ x, ¬ ChkLoc x → x ≠ 21 → τ.loc x = σ.loc x) ∧ τ.loc 21 = j ∧
      ((τ.loc 10 = 0 ∧ τ.mem = σ.mem ∧
          ∀ j' < j, ∀ t1 : ℕ, ¬ Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j' t1) ∨
       (τ.loc 10 = 1 ∧ ∃ j' < j, ∃ t1 : ℕ, Cnd σ.mem z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j' t1 ∧
          τ.mem = Function.update (Function.update σ.mem A j') (A + 1) t1)))
    (by simp [hw0]) (by simp) (Nat.zero_le _) (by push_cast; linarith) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x _ hx => by simp [State.setv, Function.update_apply, hx], by simp,
      Or.inl ⟨by simp [h10], by simp, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩⟩
  · rintro j τ - hj ⟨hl, h21, -⟩
    refine ⟨h21, ?_, ?_⟩
    · simp [hl 17 (by simp [ChkLoc]) (by norm_num), h17, abs_le]; omega
    · simp [hl 17 (by simp [ChkLoc]) (by norm_num), h17]
  · rintro j τ - hj ⟨hl, h21, hst⟩
    have g := fun x (hx : ¬ ChkLoc x) (h : x ≠ 21) => hl x hx h
    refine Ends.iteL (by simp [hw0]) (by simp) ?_ ?_
    · intro h0'
      simp at h0'
      rcases hst with ⟨ht10, hm, hno⟩ | ⟨h1', -⟩
      swap
      · rw [h1'] at h0'; norm_num at h0'
      have hj' : j ≤ W0 := by omega
      have := chk_run lim P d τ n K z t ys lc u0 r0 u1 r1 W0 W1 a0 a1 j c2
        (by rw [g 0 (by simp [ChkLoc]) (by norm_num), h0])
        (by rw [g 1 (by simp [ChkLoc]) (by norm_num), h1])
        (by rw [g 6 (by simp [ChkLoc]) (by norm_num), h6])
        (by rw [g 7 (by simp [ChkLoc]) (by norm_num), h7])
        (by rw [g 8 (by simp [ChkLoc]) (by norm_num), h8])
        (by rw [g 9 (by simp [ChkLoc]) (by norm_num), h9])
        (by rw [g 13 (by simp [ChkLoc]) (by norm_num), h13])
        (by rw [g 14 (by simp [ChkLoc]) (by norm_num), h14])
        (by rw [g 15 (by simp [ChkLoc]) (by norm_num), h15])
        (by rw [g 16 (by simp [ChkLoc]) (by norm_num), h16])
        (by rw [g 17 (by simp [ChkLoc]) (by norm_num), h17])
        (by rw [g 18 (by simp [ChkLoc]) (by norm_num), h18])
        (by rw [g 19 (by simp [ChkLoc]) (by norm_num), h19])
        (by rw [g 20 (by simp [ChkLoc]) (by norm_num), h20])
        h21
        (by rw [g 25 (by simp [ChkLoc]) (by norm_num), h25])
        hw bt bys (by exact_mod_cast hj') (by exact_mod_cast bW0) ⟨by positivity, by exact_mod_cast bW1⟩
        blc bu0 br0 bu1 br1 (by omega) (fun t1 ht1 => by have : t1 ≤ W1 := by exact_mod_cast ht1
                                                         omega)
        (by rw [hm]; exact be0 j hj') (fun t1 ht1 => by rw [hm]; exact be1 t1 (by exact_mod_cast ht1))
        hts
      refine Ends.mono this (by simp [Cond.cost, Expr.cost]) ?_
      rintro σ' ⟨hl', hres⟩
      have hl'' : ∀ x, ¬ ChkLoc x → x ≠ 21 → σ'.loc x = σ.loc x := fun x hx h =>
        (hl' x hx).trans (g x hx h)
      refine ⟨(hl' 21 (by simp [ChkLoc])).trans h21, ?_⟩
      refine ⟨fun x hx h => ?_, by simp, ?_⟩
      · simp [State.setv, Function.update_apply, h, hl'' x hx h]
      rcases hres with ⟨hf1, t1, hC, hmem⟩ | ⟨hf0, hmem, hno'⟩
      · right
        refine ⟨by simp [hf1], j, by omega, t1, by rw [← hm]; exact hC, ?_⟩
        simp [hmem, hm, hA]
      · left
        refine ⟨by simp [hf0, ht10], by simp [hmem, hm], ?_⟩
        intro j' hj' t1
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
        · exact hno j' h' t1
        · rw [← hm]; exact hno' t1
    · intro hne
      refine Ends.skip' ⟨by simp [h21], fun x hx h => ?_, by simp, ?_⟩
      · simp [State.setv, Function.update_apply, h, g x hx h]
      rcases hst with ⟨h0', -⟩ | ⟨h1', j', hj', t1, hC, hm⟩
      · simp [h0'] at hne
      · right
        exact ⟨by simp [h1'], j', by omega, t1, hC, by simp [hm]⟩
  · simp [forOv]; omega
  · rintro τ ⟨hl, h21, hst⟩
    refine Ends.setL (by simp) (by simp [forOv]; omega) ?_
    rcases hst with ⟨h0', hm, hno⟩ | ⟨h1', j', hj', t1, hC, hm⟩
    · refine ⟨fun a _ _ => by simp [hm], Or.inr ⟨by simp [h0'], fun j hj t1 => hno j (by omega) t1⟩⟩
    · refine ⟨fun a ha1 ha2 => ?_, Or.inl ⟨by simp [h1'], j', t1, by omega, hC, ?_, ?_⟩⟩
      · simp [hm, Function.update_apply, ha1, ha2]
      · simp [hm, Function.update_apply]
      · simp [hm, Function.update_apply]

end IntervalMaxCutEPTAS.Impl.F6
end


