-- Prove2me | solution 1 for UnitaryProducts.Paper.frameMult_eq_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:18:24.505907+00:00
-- url     : https://prove2.me/submissions/26f89adb-afd3-4367-8611-66efd94c99e3

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_9e.hex_3d.Thm_UnitaryProducts_Corrector_frameMult_eq_tsum
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ}
    (hx : ∀ n : ℤ, n ≠ 0 → x ≠ 2 * π*n) :
    UnitaryProducts.Corrector.frameMult x = ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2) := by
  by_cases h0 : x = 0
  · subst x
    have hz := (tsum_zero_pnat_eq_tsum_nat hasSum_zeta_two.summable).trans hasSum_zeta_two.tsum_eq
    -- `decide` checks the natural-number fact `2 ≠ 0` that `zero_pow` needs to rewrite `0 ^ 2`.
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero, zero_add] at hz
    calc
      UnitaryProducts.Corrector.frameMult 0 = (2/(4*π^2)) * (∑' n : ℕ+, 1/(n:ℝ)^2) := by
        rw [UnitaryProducts.Corrector.frameMult, if_pos rfl, hz]
        field_simp
        ring
      _ = ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-0^2) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring
  · refine UnitaryProducts.Corrector.frameMult_eq_tsum fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using h0
    · exact hx n hn
end UnitaryProducts.Paper
