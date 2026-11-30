-- Prove2me | solution 1 for Auto.bestConst_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:42:48.410136+00:00
-- url     : https://prove2.me/submissions/fdd0ae23-ecc8-4973-90e6-af6ab6fc991a

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c4.hex_bd.Thm_Auto_hilbertKernelL1_nonneg
public import Theorems.hex_a2.hex_78.Thm_Auto_nrm4_nonneg
public import Theorems.hex_4f.hex_bd.Thm_Auto_nrmS_nonneg
public import Theorems.hex_1f.hex_f2.Thm_Auto_phaseNorms_nonempty
public import Theorems.hex_cf.hex_b8.Thm_Auto_bestConst_nonneg
public import Theorems.hex_42.hex_54.Thm_Auto_orderedSuperorthogonal_phaseChange
public import Theorems.hex_1e.hex_20.Thm_Auto_nrmS_phaseChange
public import Theorems.hex_83.hex_17.Thm_Auto_bestConst_phaseChange
public import Theorems.hex_28.hex_35.Thm_Auto_nrm4_sq_le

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
    bestConst μ f ^ 2
      ≤ nrmS μ f ^ 2
        + hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) := by
  set R := nrmS μ f ^ 2
    + hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) with hR
  have hMnn := bestConst_nonneg hf.memLp
  have hTnn := nrmS_nonneg μ f
  have hAnn := hilbertKernelL1_nonneg N
  have hRnn : 0 ≤ R := by rw [hR]; positivity
  have hub : ∀ t ∈ phaseNorms μ f, t ≤ Real.sqrt R := by
    rintro t ⟨c, hc, rfl⟩
    have h := nrm4_sq_le (orderedSuperorthogonal_phaseChange hf c)
    rw [nrmS_phaseChange μ f c hc, bestConst_phaseChange μ f c hc] at h
    have hnn := nrm4_nonneg μ (fun x ↦ ∑ n, phaseChange f c n x)
    have h2 := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq hnn] at h2
    exact h2
  have hle : bestConst μ f ≤ Real.sqrt R := csSup_le (phaseNorms_nonempty μ f) hub
  nlinarith [hle, hMnn, Real.sq_sqrt hRnn, Real.sqrt_nonneg R]
end Auto
