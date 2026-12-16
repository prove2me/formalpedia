-- Prove2me | Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:25:11.196556+00:00
-- url     : https://prove2.me/theorems/a3838718-14ac-55dc-814a-6dec085bcd37
-- title:
--   Conjugated spatial difference quotient
-- statement:
--   For real $\eta$ and $h$, define the scalar quotient
--   $$
--   Q_{\eta,h}f(x)=\eta f(x)+\frac{f(x+h)-f(x)}{h},
--   $$
--   where the quotient term is zero when $h=0$. On the space of bounded uniformly continuous real functions on $\mathbb R$, this defines a linear operator and a continuous linear realization with operator norm bounded above by $|\eta|+2|h^{-1}|$, taking $0^{-1}=0$. The auxiliary evaluation identity identifies the continuous operator with the displayed scalar expression at every spatial point.
--
--   The identity lets the same difference quotient be used in pointwise weighted estimates and in norm estimates on bounded uniformly continuous profiles.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQIdentity.lean, lines 10-70, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_39.hex_cf.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDQCommutation
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- The conjugated raw spatial quotient used in the cap exhaustion. -/
def rawSpatialDifferenceQuotient
    (eta h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  eta * f x + spatialDifferenceQuotient h f x
/-- Linear BUC realization of the conjugated raw spatial quotient. -/
def wholeLineBUCRawSpatialDifferenceQuotientLinearMap (eta h : ℝ) :
    WholeLineBUC →ₗ[ℝ] WholeLineBUC where
  toFun := fun u => eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)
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
/-- Continuous BUC realization of the conjugated raw spatial quotient. -/
def wholeLineBUCRawSpatialDifferenceQuotientCLM (eta h : ℝ) :
    WholeLineBUC →L[ℝ] WholeLineBUC :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (σ := RingHom.id ℝ) (E := WholeLineBUC) (F := WholeLineBUC)
    (wholeLineBUCRawSpatialDifferenceQuotientLinearMap eta h)
    (|eta| + 2 * |h⁻¹|) (fun u => by
      change ‖eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤
        (|eta| + 2 * |h⁻¹|) * ‖u‖
      calc
        ‖eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)‖ ≤
            ‖eta • u‖ + ‖h⁻¹ • (wholeLineBUCTranslate h u - u)‖ :=
          by simpa only using
            (norm_add_le (eta • u)
              (h⁻¹ • (wholeLineBUCTranslate h u - u)))
        _ = |eta| * ‖u‖ + |h⁻¹| *
            ‖wholeLineBUCTranslate h u - u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |eta| * ‖u‖ + |h⁻¹| * (2 * ‖u‖) := by
          gcongr
          calc
            ‖wholeLineBUCTranslate h u - u‖ ≤
                ‖wholeLineBUCTranslate h u‖ + ‖u‖ := by
              simpa only using
                (norm_sub_le (wholeLineBUCTranslate h u) u)
            _ ≤ ‖u‖ + ‖u‖ :=
              add_le_add (wholeLineBUCTranslate_norm_le h u) le_rfl
            _ = 2 * ‖u‖ := by ring
        _ = (|eta| + 2 * |h⁻¹|) * ‖u‖ := by ring)
@[simp] theorem wholeLineBUCRawSpatialDifferenceQuotientCLM_coe
    (eta h : ℝ) (u : WholeLineBUC) :
    (wholeLineBUCRawSpatialDifferenceQuotientCLM eta h u).1 =
      rawSpatialDifferenceQuotient eta h u.1 := by
  funext x
  change (eta • u + h⁻¹ • (wholeLineBUCTranslate h u - u)).1 x = _
  simp [rawSpatialDifferenceQuotient, spatialDifferenceQuotient,
    div_eq_mul_inv, smul_eq_mul]
  ring
end Chemotaxis.Paper1
end
end


