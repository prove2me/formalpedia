-- Prove2me | solution 1 for Auto.integrable_sqFun_sq_mul_bigH
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:03:26.655398+00:00
-- url     : https://prove2.me/submissions/5d553702-851b-43c1-98cf-de9efe8625ab

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_84.hex_b9.Thm_Auto_integrable_pow4_sqFun
public import Theorems.hex_97.hex_f4.Thm_Auto_integrable_sqFun_sq_mul_normSq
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
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Integrable (fun x ↦ sqFun f x ^ 2 * bigH f x) μ := by
  have h1 : Integrable (fun x ↦ sqFun f x ^ 2 * ‖∑ n, f n x‖ ^ 2) μ :=
    integrable_sqFun_sq_mul_normSq hf (memLp_finsetSum _ fun n _ ↦ hf n)
  have h2 : Integrable (fun x ↦ (sqFun f x ^ 2) ^ 2) μ := integrable_pow4_sqFun hf
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply, bigH]
  ring
end Auto
