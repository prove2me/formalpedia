-- Prove2me | Definitions.hex_1a.hex_58.Def_EvenCycleListing723_RAM_P_ClearBall
-- name    : EvenCycleListing723_RAM_P_ClearBall
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:35:03.107571+00:00
-- url     : https://prove2.me/theorems/1a58ca5a-1307-4774-9aee-1a0f57e5be05
-- title:
--   Proof: clearing the marks
-- statement:
--   The procedure resetting all BFS marks meets its specification.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECL
open Light

theorem clearBall_ok (c : Ctx) : S_clearBall c := by
  intro _ d m _ hstd _
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  unfold clearBallB
  -- loop invariant before iteration j
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.loc 1 = j ∧ σ'.loc 0 = 0 ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ Std c σ'.mem ∧
      Same c.n [4] m σ'.mem ∧ ∀ v < j, ar c.n σ'.mem 4 v = 0
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [frame_zero, hB0], hstd.1⟩
  refine Ends.forL' 0 c.n (Nat.zero_le _) I (fun _ => 60)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · -- initialisation
    refine ⟨by simp, by simp [frame_zero], locs_update (fun x => by simp [frame_zero, hB0]) 1 le_rfl hB0,
      hstd, Same.refl _ _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · -- the loop test
    intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe ⟨hI.2.2.1, hI.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hI.2.2.2.1.2]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · -- the body: mark[j] := 0
    intro j σ' _ hj hI
    obtain ⟨h1, h0, hloc, hst, hsame, hdone⟩ := hI
    have hPB : PB c.B σ' := ⟨hloc, hst.1⟩
    have haddr : (A 4 (V 1)).val σ' = (cell c.n 4 j : ℤ) := val_A_nat hst.2 4 (V 1) j (by simp [h1])
    unfold wr
    refine Ends.store' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
      (by rw [haddr]; exact c.addr (by norm_num) (by push_cast; omega)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    rw [haddr]
    simp only [Int.toNat_natCast, val_C, Nat.cast_zero]
    refine ⟨h1, by simp [h1], by simp [h0], locs_update hloc 1 (by positivity) (by push_cast; omega),
      Std.store hst le_rfl hB0, hsame.trans (Same.store (by simp) (by norm_num) _ _), fun v hv => ?_⟩
    by_cases hvj : v = j
    · subst hvj; exact ar_update_same _ _
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hvj)]; exact hdone v (by omega)
  · -- after the loop
    intro σ' hI
    obtain ⟨_, h0, _, hst, hsame, hdone⟩ := hI
    exact ⟨hst, by rw [h0], by rw [h0]; exact hB0, hsame, hdone⟩
  · -- cost
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, K, nE, C, Expr.cost, Nat.sub_zero]
    omega

end ECL


