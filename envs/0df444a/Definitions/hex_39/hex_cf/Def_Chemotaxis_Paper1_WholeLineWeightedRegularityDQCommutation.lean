-- Prove2me | Definitions.hex_39.hex_cf.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDQCommutation
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityDQCommutation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:10:39.095117+00:00
-- url     : https://prove2.me/theorems/39cf9f5b-2041-5a07-8534-aa7ea60afaf9
-- title:
--   Continuous linear spatial operators on bounded uniformly continuous profiles
-- statement:
--   For each real $a$, translation $\tau_a$ preserves addition and real scalar multiplication and satisfies $\|\tau_a u\|_\infty\le\|u\|_\infty$. For each real $h$, define the spatial difference quotient by
--   $$
--   D_hu=h^{-1}(\tau_hu-u),\qquad \|D_hu\|_\infty\le 2|h^{-1}|\,\|u\|_\infty,
--   $$
--   where the reciprocal is taken to be zero for $h=0$. Both operators are defined as linear maps and as continuous linear maps on $BUC(\mathbb R)$. For each $t>0$, convolution with the continuous integrable modified whole-line heat-gradient kernel also defines a continuous linear operator on this space.
--
--   These definitions and auxiliary bounds provide the continuous linear operators used in spatial difference-quotient commutation with the Cauchy Duhamel terms.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityDQCommutation.lean, lines 11-119, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b6.hex_e4.Def_Chemotaxis_Paper1_WholeLineCauchyBUCHeat
import Definitions.hex_be.hex_3d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTranslate
import Definitions.hex_0e.hex_c6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineBUCTranslate_norm_le (a : ℝ) (u : WholeLineBUC) :
    ‖wholeLineBUCTranslate a u‖ ≤ ‖u‖ := by
  change ‖(wholeLineBUCTranslate a u).1‖ ≤ ‖u.1‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg u.1)).2
  intro x
  exact WholeLineBUC.abs_apply_le_norm u (x + a)
theorem wholeLineBUCTranslate_add (a : ℝ) (u v : WholeLineBUC) :
    wholeLineBUCTranslate a (u + v) =
      wholeLineBUCTranslate a u + wholeLineBUCTranslate a v := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rfl
theorem wholeLineBUCTranslate_smul (a r : ℝ) (u : WholeLineBUC) :
    wholeLineBUCTranslate a (r • u) = r • wholeLineBUCTranslate a u := by
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro x
  rfl
def wholeLineBUCTranslateLinearMap (a : ℝ) :
    WholeLineBUC →ₗ[ℝ] WholeLineBUC where
  toFun := wholeLineBUCTranslate a
  map_add' := wholeLineBUCTranslate_add a
  map_smul' := wholeLineBUCTranslate_smul a
def wholeLineBUCTranslateCLM (a : ℝ) :
    WholeLineBUC →L[ℝ] WholeLineBUC :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ := RingHom.id ℝ) (E := WholeLineBUC) (F := WholeLineBUC)
    (wholeLineBUCTranslateLinearMap a) 1 (fun u => by
    change ‖wholeLineBUCTranslate a u‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using wholeLineBUCTranslate_norm_le a u)
@[simp] theorem wholeLineBUCTranslateCLM_apply
    (a : ℝ) (u : WholeLineBUC) :
    wholeLineBUCTranslateCLM a u = wholeLineBUCTranslate a u := by
  change wholeLineBUCTranslate a u = _
  rfl
def wholeLineBUCSpatialDifferenceQuotientLinearMap (h : ℝ) :
    WholeLineBUC →ₗ[ℝ] WholeLineBUC where
  toFun := fun u => h⁻¹ • (wholeLineBUCTranslate h u - u)
  map_add' := by
    intro u v
    rw [wholeLineBUCTranslate_add]
    module
  map_smul' := by
    intro r u
    rw [wholeLineBUCTranslate_smul]
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro x
    simp [smul_eq_mul]
    ring
def wholeLineBUCSpatialDifferenceQuotientCLM (h : ℝ) :
    WholeLineBUC →L[ℝ] WholeLineBUC :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ := RingHom.id ℝ) (E := WholeLineBUC) (F := WholeLineBUC)
    (wholeLineBUCSpatialDifferenceQuotientLinearMap h)
    (2 * |h⁻¹|) (fun u => by
      change ‖h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤
        2 * |h⁻¹| * ‖u‖
      rw [norm_smul, Real.norm_eq_abs]
      have hsub : ‖wholeLineBUCTranslate h u - u‖ ≤ 2 * ‖u‖ := by
        calc
          ‖wholeLineBUCTranslate h u - u‖ ≤
              ‖wholeLineBUCTranslate h u‖ + ‖u‖ := by
            simpa only using
              (norm_sub_le (wholeLineBUCTranslate h u) u)
          _ ≤ ‖u‖ + ‖u‖ :=
            add_le_add (wholeLineBUCTranslate_norm_le h u) le_rfl
          _ = 2 * ‖u‖ := by ring
      calc
        |h⁻¹| * ‖wholeLineBUCTranslate h u - u‖ ≤
            |h⁻¹| * (2 * ‖u‖) :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
        _ = (2 * |h⁻¹|) * ‖u‖ := by ring)
@[simp] theorem wholeLineBUCSpatialDifferenceQuotientCLM_apply
    (h : ℝ) (u : WholeLineBUC) (x : ℝ) :
    (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 x =
      spatialDifferenceQuotient h u.1 x := by
  change (h⁻¹ • (wholeLineBUCTranslate h u - u)).1 x = _
  simp [
    spatialDifferenceQuotient, div_eq_mul_inv]
  ring
@[simp] theorem wholeLineBUCSpatialDifferenceQuotientCLM_coe
    (h : ℝ) (u : WholeLineBUC) :
    (wholeLineBUCSpatialDifferenceQuotientCLM h u).1 =
      spatialDifferenceQuotient h u.1 := by
  funext x
  exact wholeLineBUCSpatialDifferenceQuotientCLM_apply h u x
def wholeLineCauchyHeatGradientBUCCLM (t : ℝ) (ht : 0 < t) :
    WholeLineBUC →L[ℝ] WholeLineBUC :=
  kernelConvBUCCLM (wholeLineModifiedHeatGradientKernel_continuous ht)
    (wholeLineModifiedHeatGradientKernel_integrable ht)
@[simp] theorem wholeLineCauchyHeatGradientBUCCLM_apply
    (t : ℝ) (ht : 0 < t) (u : WholeLineBUC) :
    wholeLineCauchyHeatGradientBUCCLM t ht u =
      wholeLineCauchyHeatGradientBUC t ht u := by
  rfl
end Chemotaxis.Paper1
end
end


