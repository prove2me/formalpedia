-- Prove2me | solution 1 for UnitaryProducts.PaperProof.general_series_derivative_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:22.939041+00:00
-- url     : https://prove2.me/submissions/d467cf92-2218-4725-b9ef-dbc782aa6d94

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
public import Theorems.hex_dc.hex_cd.Thm_UnitaryProducts_PaperProof_norm_cubicPowDerivative_ad_le
public import Theorems.hex_6e.hex_b6.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_derivative
public import Theorems.hex_8f.hex_e5.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_hasDerivAt_scalar
public import Theorems.hex_72.hex_f6.Thm_UnitaryProducts_PaperProof_general_series_bound
public import Theorems.hex_50.hex_58.Thm_UnitaryProducts_PaperProof_general_series_derivative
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
theorem _root_.solution [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄} {S : Set ℝ} {s : ℝ}
    (hΩd : HasDerivWithinAt Ω Ωd S s) (hDd : HasDerivWithinAt D Dd S s)
    (hu : UniqueDiffWithinAt ℝ S s) (hΩ : (Ω s).IsHermitian)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) :
    ‖derivWithin (fun t ↦ commutatorSeries c (Ω t) (D t)) S s‖ ≤
      scalarSeries c w * ‖Dd‖ + 2 * deriv (scalarSeries c) w * ‖Ωd‖ * ‖D s‖ := by
  have ha : ‖adL (Ω s)‖ < 2 * π := by
    exact (show ‖adL (Ω s)‖ ≤ w by
      simpa only [pow_one] using UnitStepsProse.ad_power_norm_le hΩ hwidth 1).trans_lt hw
  let f : ℕ → 𝕄 := fun n ↦ (c n : ℂ) •
    cubicPowDerivative (adL (Ω s)) (adL Ωd) n (D s)
  let u : ℕ → ℝ := fun n ↦ (c n * n * w ^ (n - 1)) * (2 * ‖Ωd‖ * ‖D s‖)
  have huSum : Summable u := (hc.summable_derivative hw0 hw).mul_right _
  have hb (n : ℕ) : ‖f n‖ ≤ u n := by
    dsimp only [f]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
    exact (mul_le_mul_of_nonneg_left (norm_cubicPowDerivative_ad_le hΩ hw0 hwidth Ωd (D s) n)
      (hc.nonneg n)).trans_eq (by dsimp [u]; ring)
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb huSum
  have he : ‖∑' n, f n‖ ≤ 2 * deriv (scalarSeries c) w * ‖Ωd‖ * ‖D s‖ := by
    apply (norm_tsum_le_tsum_norm hn).trans
    apply (hn.tsum_le_tsum hb huSum).trans_eq
    dsimp only [u]
    rw [tsum_mul_right, (hc.hasDerivAt_scalar hw0 hw).deriv]
    ring
  rw [(general_series_derivative hc hΩd hDd ha).derivWithin hu]
  simp_rw [← cubicPowDerivative_outer_sum]
  exact (norm_add_le _ _).trans
    (add_le_add (general_series_bound hc hΩ hw0 hw hwidth Dd) he)
end UnitaryProducts.PaperProof
