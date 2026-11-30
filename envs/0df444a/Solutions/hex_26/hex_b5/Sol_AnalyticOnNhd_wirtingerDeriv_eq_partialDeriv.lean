-- Prove2me | solution 1 for AnalyticOnNhd.wirtingerDeriv_eq_partialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:13:18.517543+00:00
-- url     : https://prove2.me/submissions/592978cb-08ef-4399-ada0-65359c4ed560

module
public import Mathlib.Analysis.Complex.Conformal
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_56.hex_12.Def_SeveralComplexVariables_CauchyRiemann
public import Theorems.hex_99.hex_a3.Thm_SeveralComplexVariables_analyticOnNhd_iff_differentiableAt_real_cauchyRiemann

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
namespace SeveralComplexVariables
namespace _root_.AnalyticOnNhd
theorem _root_.solution {U : Set (ι → ℂ)}
    {f : (ι → ℂ) → F} (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U)
    {z : ι → ℂ} (hz : z ∈ U) (i : ι) : wirtingerDeriv i f z = SeveralComplexVariables.partialDeriv i f z := by
  have hCR := (analyticOnNhd_iff_differentiableAt_real_cauchyRiemann hU).mp hf |>.2 z hz i
  rw [wirtingerDeriv, hCR, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℂ, smul_smul]
  norm_num
  rw [partialDeriv_eq_fderiv (hf z hz).differentiableAt,
    (hf z hz).differentiableAt.fderiv_restrictScalars ℝ]
  rfl
end _root_.AnalyticOnNhd
end SeveralComplexVariables
