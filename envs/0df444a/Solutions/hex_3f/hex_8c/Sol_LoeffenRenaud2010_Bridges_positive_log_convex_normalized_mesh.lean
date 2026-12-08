-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_log_convex_normalized_mesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:50:34.165875+00:00
-- url     : https://prove2.me/submissions/25908103-b052-45b5-8365-d3c1f582fc1d

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (f : ℝ → ℝ)
    (hf : ∀ x > 0, 0 < f x) (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hDiscrete : ∀ (a u : ℕ → ℝ), a 0 = 0 → LoeffenRenaud2010.LogConvexSeq a 1 →
      u 0 = 1 → (∀ n : ℕ, 0 < n → u n = ∑ k ∈ Finset.Icc 1 n, u (n-k)*a k) →
      LoeffenRenaud2010.LogConvexSeq u 0)
    (h : ℝ) (hh : 0 < h) :
    ∃ v : ℕ → ℝ,
      (∀ j : ℕ, 0 < j → v j = f (j*h) + h *
        ∑ i ∈ Finset.Ico 1 j, f (i*h) * v (j-i)) ∧
      (∀ j : ℕ, 0 < j → 0 < v j) ∧
      (∀ j : ℕ, 0 < j → (v (j+1))^2 ≤ v j * v (j+2)) := by
  let a (j : ℕ) := if j = 0 then 0 else h*f (j*h)
  have hp (j : ℕ) (hj : 0 < j) : 0 < f ((j : ℝ)*h) := hf _ (mul_pos (by exact_mod_cast hj) hh)
  have ha (j : ℕ) (hj : 0 < j) : 0 < a j := by
    simpa only [a, if_neg hj.ne'] using mul_pos hh (hp j hj)
  have hLCa : LoeffenRenaud2010.LogConvexSeq a 1 := by
    intro j hj
    have hj0 : 0 < j := by omega
    refine ⟨(ha j hj0).le, ?_⟩
    have hcv := hlog.2
    have H := hcv
      (show (j : ℝ)*h ∈ Ioi 0 from mul_pos (by exact_mod_cast hj0) hh)
      (show ((j+2 : ℕ) : ℝ)*h ∈ Ioi 0 from mul_pos (by positivity) hh)
      (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at H
    have hxmid : (1 / 2 : ℝ) * ((j : ℝ)*h) + (1 / 2 : ℝ) * (((j+2 : ℕ) : ℝ)*h) =
        ((j+1 : ℕ) : ℝ)*h := by push_cast; ring
    rw [hxmid] at H
    have H' : (f (((j+1 : ℕ) : ℝ)*h)) ^ 2 ≤ f ((j : ℝ)*h)*f (((j+2 : ℕ) : ℝ)*h) := by
      apply (Real.log_le_log_iff (pow_pos (hp (j+1) (by omega)) 2)
        (mul_pos (hp j hj0) (hp (j+2) (by omega)))).mp
      rw [Real.log_pow, Real.log_mul (hp j hj0).ne' (hp (j+2) (by omega)).ne']
      norm_num at H ⊢
      linarith
    have H'' := mul_le_mul_of_nonneg_left H' (sq_nonneg h)
    simp only [a, if_neg hj0.ne', if_neg (show j+1 ≠ 0 by omega), if_neg (show j+2 ≠ 0 by omega)]
    nlinarith only [H'']
  let step (n : ℕ) (rec : (m : ℕ) → m < n → ℝ) : ℝ :=
    if n = 0 then 1 else
        ∑ k ∈ (Finset.Icc 1 n).attach,
          rec (n-k) (by have hk := Finset.mem_Icc.mp k.property; omega) * a k
  let u : ℕ → ℝ := Nat.strongRec step
  have hu0 : u 0 = 1 := by
    rw [show u 0 = step 0 (fun m _ => u m) from Nat.strongRec_eq step 0]
    exact if_pos rfl
  have hu (n : ℕ) (hn : 0 < n) :
      u n = ∑ k ∈ Finset.Icc 1 n, u (n-k)*a k := by
    conv_lhs => rw [show u n = step n (fun m _ => u m) from Nat.strongRec_eq step n]
    simp only [step, if_neg hn.ne']
    exact Finset.sum_attach _ (fun k => u (n-k)*a k)
  have hLCu := hDiscrete a u (if_pos rfl) hLCa hu0 hu
  let v (n : ℕ) := u n / h
  refine ⟨v, ?_, ?_, ?_⟩
  · intro j hj
    rw [show v j = u j / h from rfl, hu j hj, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_succ_top (show 1 ≤ j by omega)]
    rw [Nat.sub_self, hu0, one_mul, show a j = h*f (j*h) from if_neg hj.ne',
      add_div, mul_comm h (f (j*h)), mul_div_cancel_right₀ _ hh.ne', add_comm (f (j*h))]
    congr 1
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 : 0 < k := (Finset.mem_Ico.mp hk).1
    rw [show a k = h*f (k*h) from if_neg hk0.ne']
    dsimp [v]
    field_simp
    <;> ring
  · intro j hj
    apply div_pos _ hh
    rw [hu j hj]
    have H : u (j-j) * a j ≤ ∑ k ∈ Finset.Icc 1 j, u (j-k)*a k := by
      apply Finset.single_le_sum (f := fun k => u (j-k)*a k)
      · intro k hk
        exact mul_nonneg (hLCu (j-k) (by omega)).1 (ha k (Finset.mem_Icc.mp hk).1).le
      · exact Finset.mem_Icc.mpr ⟨hj, le_rfl⟩
    rw [Nat.sub_self, hu0, one_mul] at H
    exact (ha j hj).trans_le H
  · intro j hj
    change (u (j+1)/h)^2 ≤ (u j/h) * (u (j+2)/h)
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right (hLCu j (by omega)).2 (sq_nonneg _)
