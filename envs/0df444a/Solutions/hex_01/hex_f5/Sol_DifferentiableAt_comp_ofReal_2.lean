-- Prove2me | solution 2 for DifferentiableAt.comp_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:39.704311+00:00
-- url     : https://prove2.me/submissions/e0e9c386-7d4b-4dba-a5e8-c3d1e1f530ce

/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
### Auxiliary lemmas
-/

open Complex
-- see https://leanprover.zulipchat.com/#narrow/stream/217875-Is-there-code-for-X.3F/topic/Differentiability.20of.20the.20natural.20map.20.E2.84.9D.20.E2.86.92.20.E2.84.82/near/418095234
theorem solution {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
