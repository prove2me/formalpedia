-- Prove2me | solution 1 for UnitaryProducts.PaperProof.truncBits_entry_sqrt_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:07:12.384253+00:00
-- url     : https://prove2.me/submissions/b86b82ac-ef67-4ac7-9453-0ba524439cbd

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Theorems.hex_78.hex_2a.Thm_UnitaryProducts_abs_sub_truncBits_lt
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (k : ℕ) (z : ℂ) :
    let e := z - truncBitsC k z
    ‖e‖ = Real.sqrt (e.re ^ 2 + e.im ^ 2) ∧
    Real.sqrt (e.re ^ 2 + e.im ^ 2) < Real.sqrt (2 * ((4 : ℝ)^k)⁻¹) ∧
    Real.sqrt (2 * ((4 : ℝ)^k)⁻¹) = Real.sqrt 2 * ((2 : ℝ)^k)⁻¹ := by
  intro e
  have hr : |e.re| < ((2 : ℝ)^k)⁻¹ := abs_sub_truncBits_lt k z.re
  have hi : |e.im| < ((2 : ℝ)^k)⁻¹ := abs_sub_truncBits_lt k z.im
  have hp : 0 < ((2 : ℝ)^k)⁻¹ := by positivity
  have hs : ((4 : ℝ)^k)⁻¹ = (((2 : ℝ)^k)⁻¹)^2 := by
    have he : (4 : ℝ)^k = ((2 : ℝ)^k)^2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [he, inv_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    ring
  · apply Real.sqrt_lt_sqrt (by positivity)
    rw [hs]
    have hr2 : e.re ^ 2 < (((2 : ℝ)^k)⁻¹)^2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg e.re) hp.le).mpr hr
    have hi2 : e.im ^ 2 < (((2 : ℝ)^k)⁻¹)^2 := by
      simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg e.im) hp.le).mpr hi
    linarith
  · rw [hs, Real.sqrt_mul (by norm_num), Real.sqrt_sq hp.le]
end UnitaryProducts.PaperProof
