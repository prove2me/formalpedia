-- Prove2me | solution 1 for Auto.cdw_theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:57:03.179513+00:00
-- url     : https://prove2.me/submissions/c481bfa6-5088-4e8d-8735-c95bb2180afb

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c4.hex_bd.Thm_Auto_hilbertKernelL1_nonneg
public import Theorems.hex_fa.hex_c2.Thm_Auto_hilbertKernelL1_le
public import Theorems.hex_4f.hex_bd.Thm_Auto_nrmS_nonneg
public import Theorems.hex_2c.hex_3b.Thm_Auto_nrm4_sum_le_bestConst
public import Theorems.hex_1a.hex_0b.Thm_Auto_bestConst_le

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
    nrm4 μ (fun x ↦ ∑ n, f n x) ≤ 33 * (1 + Real.log N) ^ 2 * nrmS μ f := by
  have hAnn := hilbertKernelL1_nonneg N
  have hTnn := nrmS_nonneg μ f
  have hlog : (0:ℝ) ≤ Real.log N := Real.log_natCast_nonneg N
  have hA := hilbertKernelL1_le N
  have hAsq : hilbertKernelL1 N ^ 2 ≤ 16 * (1 + Real.log N) ^ 2 := by
    nlinarith [hA, hAnn, hlog]
  have hconst : (1 + 2 * hilbertKernelL1 N ^ 2) ≤ 33 * (1 + Real.log N) ^ 2 := by
    nlinarith [hAsq, hlog]
  calc nrm4 μ (fun x ↦ ∑ n, f n x)
      ≤ bestConst μ f := nrm4_sum_le_bestConst hf.memLp
    _ ≤ (1 + 2 * hilbertKernelL1 N ^ 2) * nrmS μ f := bestConst_le hf
    _ ≤ 33 * (1 + Real.log N) ^ 2 * nrmS μ f := mul_le_mul_of_nonneg_right hconst hTnn
end Auto
