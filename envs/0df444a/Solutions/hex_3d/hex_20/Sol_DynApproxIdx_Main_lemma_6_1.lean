-- Prove2me | solution 1 for DynApproxIdx.Main.lemma_6_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:04:35.462816+00:00
-- url     : https://prove2.me/submissions/5dbaa436-381d-4e15-b674-3e70b74d8e08
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_87.hex_66.Thm_DynApproxIdx_Main_balanced_refinement_correct
import Theorems.hex_55.hex_cc.Thm_DynApproxIdx_Main_balanced_refinement_visits
import Theorems.hex_bf.hex_cd.Thm_DynApproxIdx_Main_balanced_refinement_ram

open DynApproxIdx.Main

private theorem calls_le_steps {w : ℕ} (P : DynBrooks.Program) (ω : ℕ → BitVec w)
    (k m lam : ℕ) (f : ℕ → ℕ → ℕ) (t : ℕ) : (oRun P ω k m lam f t).2 ≤ t := by
  induction t with
  | zero => simp [oRun]
  | succ t ih =>
    rw [oRun, Function.iterate_succ_apply']
    change (oStep P ω m f (oRun P ω k m lam f t)).2 ≤ t + 1
    unfold oStep
    split <;> dsimp only <;> omega

theorem solution :
    ∃ (P : DynBrooks.Program) (C : ℝ) (cw : ℕ),
      ∀ (k m lam : ℕ) (f : ℕ → ℕ → ℕ), IsBMRDInput k m lam f →
        ∀ w : ℕ, cw * Nat.clog 2 (m + lam + 3) ≤ w → ∀ ω : ℕ → BitVec w,
          ∃ T : ℕ, Halted P (oRun P ω k m lam f T).1 ∧
            (T : ℝ) ≤ C * k * lam * Real.logb 2 m ∧
            ((oRun P ω k m lam f T).2 : ℝ) ≤ C * k * lam * Real.logb 2 m ∧
            BMRDAnswer k m lam f (oRun P ω k m lam f T).1.output := by
  obtain ⟨P, D, cw, driver⟩ := balanced_refinement_ram
  refine ⟨P, 29 * D, cw, ?_⟩
  intro k m lam f h w hw ω
  let res := BalancedRefinement.run k m lam f
  obtain ⟨T, qs, halt, steps, output⟩ := driver k m lam f h w hw ω
  obtain ⟨partition, size⟩ := balanced_refinement_correct k m lam f h
  have visits := balanced_refinement_visits k m lam f [(0,m)]
  change res.2 ≤ (2*k+1)*(lam+1) at visits
  change res.1.1.length ≤ 5*k*lam at size
  change T ≤ D * ((res.2 + lam + 1) * (Nat.clog 2 m + 1) + res.1.1.length) at steps
  obtain ⟨hk, hkm, hlam, _⟩ := h
  have product : lam ≤ k*lam := Nat.le_mul_of_pos_left lam hk
  have visit_bound : res.2 + lam + 1 ≤ 8*k*lam := by
    have bound := Nat.mul_le_mul (show 2*k+1 ≤ 3*k by omega) (show lam+1 ≤ 2*lam by omega)
    have scale : 3*k*(2*lam) = 6*(k*lam) := by ring
    rw [scale] at bound
    rw [Nat.mul_assoc]; omega
  have two_le : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have one_le : 1 ≤ Real.logb 2 m := by
    calc 1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
         _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) two_le
  have logs : (Nat.clog 2 m : ℝ) + 1 ≤ 3 * Real.logb 2 m := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 m by linarith)
    rw [← Real.natCeil_logb_natCast]
    change (⌈Real.logb 2 m⌉₊ : ℝ) + 1 ≤ 3 * Real.logb 2 m
    linarith only [hceil, one_le]
  have visit_real : (res.2 : ℝ) + lam + 1 ≤ 8*k*lam := by exact_mod_cast visit_bound
  have size_real : (res.1.1.length : ℝ) ≤ 5*k*lam*Real.logb 2 m := by
    calc (res.1.1.length : ℝ) ≤ 5*k*lam := by exact_mod_cast size
         _ ≤ _ := le_mul_of_one_le_right (by positivity) one_le
  have time_bound : (T : ℝ) ≤ 29*D*k*lam*Real.logb 2 m := by
    calc (T : ℝ) ≤ D * (((res.2 : ℝ) + lam + 1) * (Nat.clog 2 m + 1) + res.1.1.length) := by
           exact_mod_cast steps
         _ ≤ D * ((8*k*lam) * (3*Real.logb 2 m) + 5*k*lam*Real.logb 2 m) := by
           apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
           exact add_le_add (mul_le_mul visit_real logs (by positivity) (by positivity)) size_real
         _ = _ := by ring
  refine ⟨T, halt, time_bound, ?_, qs, res.1.1, res.1.2, output, partition, size⟩
  exact le_trans (by exact_mod_cast calls_le_steps P ω k m lam f T) time_bound
