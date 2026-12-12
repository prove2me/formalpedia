-- Prove2me | Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
-- name    : SymBoolFunc_AnalyticCircleSeries
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:26:19.334107+00:00
-- url     : https://prove2.me/theorems/b9efaa4c-baee-5daa-b57d-0f5afad48e9b
-- title:
--   Restriction of a function analytic on the closed unit disk to the circle $\mathbb R/\mathbb Z$
-- statement:
--   - **`analyticCircleMap f hf`**: for $f$ complex-analytic on a neighbourhood of the closed unit disk $|z|\le1$, the continuous function $t\mapsto f(e^{2\pi it})$ on $\mathbb R/\mathbb Z$. The `@[simp]` lemma unfolds its value.
--
--   This lets Fourier analysis on $\mathbb R/\mathbb Z$ be applied to boundary values of holomorphic functions. Examples are Parseval for the coefficients $\phi_j$ of $\mathcal C/\mathcal D$ in Lemma 6.3(a), and the $\|\cdot\|_2$ norms of rational functions $\varrho_1/\mathcal D_1$ in the model-space Lemmas 6.4–6.5.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Auxiliary to Section 6 (Parseval in Lemma 6.3(a), model spaces in Lemmas 6.4–6.5). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AnalyticCircleSeries.lean

import Mathlib
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients

namespace SymBoolFunc

open Metric MeasureTheory

noncomputable def analyticCircleMap (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) : C(AddCircle (1 : ℝ), ℂ) where
  toFun t := f (unitCircleParam t)
  continuous_toFun := hf.continuousOn.comp_continuous continuous_unitCircleParam
    (fun t ↦ by simp only [mem_closedBall, dist_zero_right, norm_unitCircleParam, le_refl])

@[simp] theorem analyticCircleMap_apply (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (t : AddCircle (1 : ℝ)) :
    analyticCircleMap f hf t = f (unitCircleParam t) := rfl

end SymBoolFunc


