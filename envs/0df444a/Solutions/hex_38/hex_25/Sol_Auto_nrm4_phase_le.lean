-- Prove2me | solution 1 for Auto.nrm4_phase_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:26:37.31621+00:00
-- url     : https://prove2.me/submissions/b7d6ddcf-8f9d-4c38-be40-dea9eb90ab45

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
public import Theorems.hex_eb.hex_eb.Thm_Auto_norm_sum_le_sqrt_mul_sqFun
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_56.hex_1b.Thm_Auto_pow4_nonneg
public import Theorems.hex_50.hex_1b.Thm_Auto_pow4S_nonneg
public import Theorems.hex_c6.hex_37.Thm_Auto_memLp_sqFun
public import Theorems.hex_c7.hex_d2.Thm_Auto_memLp_phaseCombination
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    nrm4 μ (fun x ↦ ∑ n, c n * f n x) ≤ Real.sqrt N * nrmS μ f := by
  have hS := memLp_sqFun hf
  have hint1 : Integrable (fun x ↦ ‖∑ n, c n * f n x‖ ^ 4) μ :=
    (memLp_phaseCombination hf c).integrable_norm_pow (p := 4) (by norm_num)
  have hintS : Integrable (fun x ↦ sqFun f x ^ 4) μ := by
    have h := hS.integrable_norm_pow (p := 4) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only []
    rw [Real.norm_of_nonneg (sqFun_nonneg f x)]
  have hint2 : Integrable (fun x ↦ (Real.sqrt N * sqFun f x) ^ 4) μ := by
    have : ∀ x : α, (Real.sqrt N * sqFun f x) ^ 4
        = (Real.sqrt N) ^ 4 * sqFun f x ^ 4 := fun x ↦ by ring
    rw [funext this]
    exact hintS.const_mul _
  have hmono : pow4 μ (fun x ↦ ∑ n, c n * f n x)
      ≤ ∫ x, (Real.sqrt N * sqFun f x) ^ 4 ∂μ := by
    refine integral_mono hint1 hint2 fun x ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_sqrt_mul_sqFun f c hc x) 4
  have hval : (∫ x, (Real.sqrt N * sqFun f x) ^ 4 ∂μ) = (N : ℝ) ^ 2 * pow4S μ f := by
    have h4 : (Real.sqrt N) ^ 4 = (N : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    have : ∀ x : α, (Real.sqrt N * sqFun f x) ^ 4
        = (N : ℝ) ^ 2 * sqFun f x ^ 4 := fun x ↦ by rw [mul_pow, h4]
    rw [funext this, MeasureTheory.integral_const_mul, pow4S]
  rw [nrm4, nrmS]
  have hstep : pow4 μ (fun x ↦ ∑ n, c n * f n x) ≤ (N : ℝ) ^ 2 * pow4S μ f := by
    rw [← hval]; exact hmono
  calc pow4 μ (fun x ↦ ∑ n, c n * f n x) ^ ((1:ℝ)/4)
      ≤ ((N : ℝ) ^ 2 * pow4S μ f) ^ ((1:ℝ)/4) :=
        Real.rpow_le_rpow (pow4_nonneg _ _) hstep (by norm_num)
    _ = Real.sqrt N * pow4S μ f ^ ((1:ℝ)/4) := by
        rw [Real.mul_rpow (by positivity) (pow4S_nonneg _ _)]
        congr 1
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (by positivity),
          Real.sqrt_eq_rpow]
        norm_num
end Auto
