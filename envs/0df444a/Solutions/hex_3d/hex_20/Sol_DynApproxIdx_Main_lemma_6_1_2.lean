-- Prove2me | solution 2 for DynApproxIdx.Main.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:42:22.238287+00:00
-- url     : https://prove2.me/submissions/2ae1871a-d579-48fe-94d8-5dfc77f926f2

import Theorems.hex_b2.hex_78.Thm_DynApproxIdx_Main_balanced_native_trace
import Theorems.hex_8c.hex_25.Thm_DynApproxIdx_Main_balanced_native_execution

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
  refine ⟨balancedOracleProgram, 4132, 6, ?_⟩
  intro k m lam f input w hw ω
  obtain ⟨v,T,H,B,n,path,good,valid,size,work⟩ := balanced_native_trace input
  obtain ⟨t,qs,steps,halt,out⟩ := balanced_native_execution k m lam f input w hw ω v T H B n path good
  let L := H ++ T ++ descendingBuckets B v
  have hk := input.1
  have hl := input.2.2.1
  have hm := input.2.1
  have weight : v ≤ lam := good.bound
  have bits : 1 ≤ Real.logb 2 m := by
    calc 1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
         _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ m by omega))
  have capLog : (Nat.clog 2 m : ℝ) ≤ 2*Real.logb 2 m := by
    rw [← Real.natCeil_logb_natCast]
    change (⌈Real.logb 2 m⌉₊ : ℝ) ≤ 2*Real.logb 2 m
    have bound := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 m by linarith)
    linarith only [bound,bits]
  have charge : n ≤ 28*(k*lam) := by
    calc n ≤ (4*k+10)*(lam+1) := work
         _ ≤ (14*k)*(2*lam) := Nat.mul_le_mul (by omega) (by omega)
         _ = _ := by ring
  have cost : 120+12*(Nat.clog 2 m : ℝ) ≤ 144 * Real.logb 2 m := by linarith only [bits,capLog]
  have nr : (n : ℝ) ≤ 28*((k:ℝ)*lam) := by exact_mod_cast charge
  have bill := mul_le_mul nr cost (by positivity) (by positivity)
  have short : 30+10*L.length+8*v+12 ≤ 100*(k*lam) := by
    change L.length ≤ 5*k*lam at size
    rw [Nat.mul_assoc] at size
    have := Nat.le_mul_of_pos_left lam hk
    omega
  have shortR : (30:ℝ)+10*L.length+8*v+12 ≤ 100*((k:ℝ)*lam) := by exact_mod_cast short
  have shortLog := shortR.trans (le_mul_of_one_le_right (by positivity) bits)
  have tr : (t:ℝ) ≤ 30+(n:ℝ)*(120+12*(Nat.clog 2 m : ℝ))+(10*(L.length : ℝ)+8*v+12) := by exact_mod_cast steps
  have bound : (t:ℝ) ≤ 4132*k*lam*Real.logb 2 m := by linarith only [tr,bill,shortLog]
  exact ⟨t,halt,bound,(show ((oRun balancedOracleProgram ω k m lam f t).2 : ℝ) ≤ t by
    exact_mod_cast calls_le_steps balancedOracleProgram ω k m lam f t).trans bound,qs,L,v,out,valid,size⟩
