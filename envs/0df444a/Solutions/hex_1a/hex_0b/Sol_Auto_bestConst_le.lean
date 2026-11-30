-- Prove2me | solution 1 for Auto.bestConst_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:50:56.687486+00:00
-- url     : https://prove2.me/submissions/fb00e2ac-6ba1-46b2-a1b8-93d0258cb29f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c4.hex_bd.Thm_Auto_hilbertKernelL1_nonneg
public import Theorems.hex_4f.hex_bd.Thm_Auto_nrmS_nonneg
public import Theorems.hex_cf.hex_b8.Thm_Auto_bestConst_nonneg
public import Theorems.hex_0a.hex_f4.Thm_Auto_bestConst_sq_le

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
    bestConst μ f ≤ (1 + 2 * hilbertKernelL1 N ^ 2) * nrmS μ f := by
  have hMnn := bestConst_nonneg hf.memLp
  have hTnn := nrmS_nonneg μ f
  have hAnn := hilbertKernelL1_nonneg N
  have hq := bestConst_sq_le hf
  by_contra hcon
  rw [not_le] at hcon
  have hM0 : 0 < bestConst μ f := by nlinarith [hcon, hTnn, hAnn]
  nlinarith [hq, hcon, hM0, hTnn, hAnn,
    mul_lt_mul_of_pos_right hcon hM0]
end Auto
