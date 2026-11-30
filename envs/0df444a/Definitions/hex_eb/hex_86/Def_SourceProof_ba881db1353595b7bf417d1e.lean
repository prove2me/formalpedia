-- Prove2me | Definitions.hex_eb.hex_86.Def_SourceProof_ba881db1353595b7bf417d1e
-- name    : SourceProof_ba881db1353595b7bf417d1e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T18:13:11.520603+00:00
-- url     : https://prove2.me/theorems/eb865ba1-071e-470c-8c35-1b3c88a6f326
-- title:
--   StochLean source theorem: StochLean.contDiff_complex_coordinate_component
-- statement:
--   For a complex-differentiable function $f:\mathbb C\to\mathbb C$ and any continuous real-linear functional $L:\mathbb C\to\mathbb R$, the real coordinate function $(x,y)\mapsto L(f(x+iy))$ is continuously differentiable to arbitrary order.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/ForMathlib/Analysis/ComplexCoordinateDerivatives.lean#L38-L41

import Definitions.hex_00.hex_a3.Def_StochLean_ForMathlib_Analysis_ComplexCoordinateDerivatives_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Real coordinate derivatives of complex analytic functions

The coordinate map sends (x,y) to x + iy. Real and imaginary components
are handled uniformly by a real continuous linear functional. The two
Hessian indices are ordered, and the second imaginary derivative has its
actual negative sign through I squared.
-/

@[expose] public section

namespace StochLean

theorem _root_.Prove2MeSourceProof.h_ba881db1353595b7bf417d1e {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (L : ℂ →L[ℝ] ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : Fin 2 → ℝ ↦ L (f (complexCoordinates x))) :=
  L.contDiff.comp ((hf.contDiff.restrict_scalars ℝ).comp StochLean.complexCoordinates.contDiff)
end StochLean


