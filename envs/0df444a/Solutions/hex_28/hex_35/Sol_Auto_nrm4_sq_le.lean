-- Prove2me | solution 1 for Auto.nrm4_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:35:40.303025+00:00
-- url     : https://prove2.me/submissions/76c0fdc6-7d32-410b-b905-e7c29661c0bd

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_4a.hex_60.Thm_Auto_integrable_sq_bigH
public import Theorems.hex_9a.hex_72.Thm_Auto_page9_bound
public import Theorems.hex_2e.hex_bb.Thm_Auto_nrm2_add_le
public import Theorems.hex_6b.hex_b9.Thm_Auto_nrm2_normSq_eq
public import Theorems.hex_8d.hex_c6.Thm_Auto_nrm2_sqFun_eq
public import Theorems.hex_84.hex_b9.Thm_Auto_integrable_pow4_sqFun
public import Theorems.hex_14.hex_5f.Thm_Auto_integrable_sqFun_sq_mul_bigH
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
    (hf : OrderedSuperorthogonal μ f) :
    nrm4 μ (fun x ↦ ∑ n, f n x) ^ 2
      ≤ nrmS μ f ^ 2
        + hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) := by
  have hpt : ∀ x : α, ‖∑ n, f n x‖ ^ 2 = sqFun f x ^ 2 + bigH f x := by
    intro x
    unfold bigH
    ring
  have h1 : nrm2 μ (fun x ↦ ‖∑ n, f n x‖ ^ 2)
      = nrm2 μ (fun x ↦ sqFun f x ^ 2 + bigH f x) := by
    unfold nrm2
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only []
      rw [hpt x])
  rw [← nrm2_normSq_eq, h1]
  refine (nrm2_add_le (integrable_pow4_sqFun hf.memLp) (integrable_sq_bigH hf.memLp)
    (integrable_sqFun_sq_mul_bigH hf.memLp)).trans ?_
  rw [nrm2_sqFun_eq]
  linarith [page9_bound hf]
end Auto
