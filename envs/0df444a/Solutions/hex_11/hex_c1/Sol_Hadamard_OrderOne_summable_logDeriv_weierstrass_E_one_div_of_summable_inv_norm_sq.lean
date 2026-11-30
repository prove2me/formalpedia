-- Prove2me | solution 1 for Hadamard.OrderOne.summable_logDeriv_weierstrass_E_one_div_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:02:56.302264+00:00
-- url     : https://prove2.me/submissions/96710cbf-991b-4da1-807c-afe62b29f05c

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_2d.hex_14.Def_Hadamard_OrderOne_LocallyUniformProduct
import Definitions.hex_6f.hex_14.Def_Hadamard_OrderOne_LogDeriv
import Theorems.hex_5e.hex_d3.Thm_Hadamard_OrderOne_logDeriv_weierstrass_E_one_div
import Theorems.hex_de.hex_f6.Thm_Hadamard_OrderOne_finite_norm_le_of_summable_inv_norm_sq
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Filter
open scoped BigOperators
open Hadamard
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {ι : Type} {z : ι → ℂ}
    (hz0 : ∀ i, z i ≠ 0)
    (h : Summable (fun i : ι => (1 : ℝ) / ‖z i‖ ^ 2))
    (x : ℂ) (hx : ∀ i, x ≠ z i) :
    Summable (fun i : ι => logDeriv (fun w : ℂ => weierstrass_E 1 (w / z i)) x) := by
  classical
  by_cases hx0 : x = 0
  · subst hx0
    -- In this case each term is `0`, so the series is trivially summable.
    have hzero : (fun i : ι => logDeriv (fun w : ℂ => weierstrass_E 1 (w / z i)) (0 : ℂ)) = 0 := by
      funext i
      have hz : (0 : ℂ) ≠ z i := by simpa using (hz0 i).symm
      -- Use the explicit formula for the log-derivative, which becomes `0`.
      simpa using (logDeriv_weierstrass_E_one_div (a := z i) (x := (0 : ℂ)) (hz0 i) hz)
    simp only [hzero]
    exact (summable_zero : Summable (0 : ι → ℂ))
  · have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let g : ι → ℝ := fun i => (2 * ‖x‖) * ((1 : ℝ) / ‖z i‖ ^ 2)
    have hg : Summable g := by
      simpa [g, mul_assoc, mul_left_comm, mul_comm] using h.mul_left (2 * ‖x‖)
    refine Summable.of_norm_bounded_eventually (f := fun i : ι =>
        logDeriv (fun w : ℂ => weierstrass_E 1 (w / z i)) x) (g := g) hg ?_
    -- Outside a finite set of small `‖z i‖`, we have `‖x/(z i*(x - z i))‖ ≤ 2‖x‖/‖z i‖²`.
    let S : Set ι := {i : ι | ‖z i‖ ≤ (2 : ℝ) * ‖x‖}
    have hSfinite : S.Finite :=
      finite_norm_le_of_summable_inv_norm_sq (z := z) hz0 h
        (R := (2 : ℝ) * ‖x‖) (by nlinarith [hx_norm_pos])
    have hnotS : ∀ᶠ i in (cofinite : Filter ι), i ∉ S := by
      have : (Sᶜ : Set ι) ∈ (cofinite : Filter ι) := by
        exact Filter.mem_cofinite.2 (by simpa using hSfinite)
      simpa using this
    filter_upwards [hnotS] with i hi
    have hz_gt : (2 : ℝ) * ‖x‖ < ‖z i‖ := by
      have : ¬‖z i‖ ≤ (2 : ℝ) * ‖x‖ := by simpa [S] using hi
      exact lt_of_not_ge this
    have hz_pos : 0 < ‖z i‖ := norm_pos_iff.2 (hz0 i)
    have hxa : x ≠ z i := hx i
    have hdist_pos : 0 < ‖x - z i‖ := norm_pos_iff.2 (sub_ne_zero.mpr hxa)
    have hdist_lower : (1 / 2 : ℝ) * ‖z i‖ ≤ ‖x - z i‖ := by
      have hx_lt : ‖x‖ < (1 / 2 : ℝ) * ‖z i‖ := by linarith [hz_gt]
      have hsub_lt : (1 / 2 : ℝ) * ‖z i‖ < ‖z i‖ - ‖x‖ := by linarith [hx_lt]
      have hsub_le : ‖z i‖ - ‖x‖ ≤ ‖x - z i‖ := by
        have := norm_sub_norm_le (z i) x
        -- `‖z‖ - ‖x‖ ≤ ‖z - x‖ = ‖x - z‖`
        simpa [norm_sub_rev] using this
      exact le_trans (le_of_lt hsub_lt) hsub_le
    -- Reduce to a norm estimate.
    have hterm :
        ‖logDeriv (fun w : ℂ => weierstrass_E 1 (w / z i)) x‖ =
          ‖x / (z i * (x - z i))‖ := by
      have := logDeriv_weierstrass_E_one_div (a := z i) (x := x) (hz0 i) hxa
      simp [this]
    rw [hterm]
    have hzxa_pos : 0 < ‖z i‖ * ‖x - z i‖ := mul_pos hz_pos hdist_pos
    have hhalf_pos : 0 < (1 / 2 : ℝ) * ‖z i‖ ^ 2 := by positivity
    have hden_le : (1 / 2 : ℝ) * ‖z i‖ ^ 2 ≤ ‖z i‖ * ‖x - z i‖ := by
      -- `‖x - z‖ ≥ (1/2)‖z‖`.
      have : ‖z i‖ * ((1 / 2 : ℝ) * ‖z i‖) ≤ ‖z i‖ * ‖x - z i‖ :=
        mul_le_mul_of_nonneg_left hdist_lower (le_of_lt hz_pos)
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
    have hinv_le : (1 : ℝ) / (‖z i‖ * ‖x - z i‖) ≤ (2 : ℝ) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
      have hinv_le' :
          (1 : ℝ) / (‖z i‖ * ‖x - z i‖) ≤ (1 : ℝ) / ((1 / 2 : ℝ) * ‖z i‖ ^ 2) :=
        (one_div_le_one_div_of_le hhalf_pos hden_le)
      have : (1 : ℝ) / ((1 / 2 : ℝ) * ‖z i‖ ^ 2) = (2 : ℝ) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
        field_simp
      exact hinv_le'.trans_eq this
    have hnorm :
        ‖x / (z i * (x - z i))‖ ≤ (2 * ‖x‖) * ((1 : ℝ) / ‖z i‖ ^ 2) := by
      -- `‖x/(z*(x-z))‖ = ‖x‖ / (‖z‖*‖x-z‖)`.
      have : ‖x / (z i * (x - z i))‖ = ‖x‖ * ((1 : ℝ) / (‖z i‖ * ‖x - z i‖)) := by
        simp [div_eq_mul_inv, mul_comm]
      rw [this]
      have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
      have hmul :=
        mul_le_mul_of_nonneg_left hinv_le hx_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    simpa [g] using hnorm
end Hadamard.OrderOne
