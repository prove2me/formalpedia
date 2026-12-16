-- Prove2me | Definitions.hex_4d.hex_f3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPlateauComparisonNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityPlateauComparisonNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:58:34.3151+00:00
-- url     : https://prove2.me/theorems/4df3cf6d-df92-5b6b-b5a8-fc0bcf908a19
-- title:
--   Spatial regularity of positive-time co-moving restarts
-- statement:
--   Assume the parameter regime for the whole-line Cauchy problem with a global upper bound. For a bounded uniformly continuous initial profile $u_0$ on $\mathbb R$ with $u_0(x)\ge0$ for every $x$, let $u$ be the canonical global solution. For arbitrary $c,t_0\in\mathbb R$ and every $t\in\mathbb R$ with $t_0+t>0$,
--   $$
--   x\longmapsto u\bigl(t_0+t,x+c(t_0+t)\bigr)\quad\text{belongs to }C^2(\mathbb R).
--   $$
--
--   The theorem supplies twice continuously differentiable spatial slices of the co-moving restart whenever the absolute solution time is strictly positive.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityPlateauComparisonNatural.lean, lines 21-30, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_f5.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySlice
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Every spatial slice of a positive-time canonical restart is `C²`. -/
theorem wholeLineCauchyGlobal_coMovingRestart_contDiff_two
    (p : CMParams) (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (c t₀ : ℝ) {t : ℝ} (ht : 0 < t₀ + t) :
    ContDiff ℝ 2 (fun x =>
      wholeLineCauchyGlobalU p u₀ (t₀ + t)
        (x + c * (t₀ + t))) := by
  exact wholeLineCauchyGlobalU_coMoving_contDiff_two_positive
            p hregime u₀ hu₀ (c := c) ht
end Chemotaxis.Paper1
end
end


