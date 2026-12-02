-- Prove2me | solution 1 for UnitaryProducts.PaperProof.general_series_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:29.087056+00:00
-- url     : https://prove2.me/submissions/76f9ceeb-9fa9-4662-b566-b84427b8c3f9

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_cf.hex_2c.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_contDiffAt_apply
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω D : ℝ → 𝕄} {S : Set ℝ} {w : ℝ} (hw : w < 2 * π)
    (hΩ : ∀ s ∈ S, (Ω s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ S), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 1 Ω S) (hcD : ContDiffOn ℝ 1 D S) :
    ContDiffOn ℝ 1 (fun s ↦ commutatorSeries c (Ω s) (D s)) S := by
  intro s hs
  have ha : ‖adL (Ω s)‖ < 2 * π := by
    exact (show ‖adL (Ω s)‖ ≤ w by
      simpa only [pow_one] using UnitStepsProse.ad_power_norm_le (hΩ s hs)
        (hwidth s hs) 1).trans_lt hw
  have hlocal := (hc.contDiffAt_apply (adLCLM d) (Ω s) (D s) ha).restrict_scalars ℝ
  exact hlocal.comp_contDiffWithinAt s ((hcΩ.prodMk hcD) s hs)
end UnitaryProducts.PaperProof
