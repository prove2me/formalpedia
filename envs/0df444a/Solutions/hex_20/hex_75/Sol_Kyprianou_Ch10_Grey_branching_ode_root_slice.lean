-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_root_slice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:29:49.766292+00:00
-- url     : https://prove2.me/submissions/f957f64b-4eb1-47c4-879e-20203d1c6178

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Step B4b-A of the keystone cumulant-ODE build: the constant θ-slice at a
root of the branching mechanism.

If `f(θ) = psi T θ = 0` then the constant slice `v ≡ θ` satisfies the ODE:
its derivative is `0 = -f(θ)`, it stays nonnegative (θ ≥ 0), and `v 0 = θ`.
This covers every root case of the assembly — including the Feller root
`θ = 14/9`, the root `θ = 0` when killing = 0 (since `psi T 0 = -killing`),
and every interior root of a general mechanism. The non-root cases
(`f(θ) ≠ 0`, θ > 0 interior branch; θ = 0 with killing > 0, departure from 0)
are separate nodes. -/
theorem solution (T : Mechanism.Parameters) :
    ∀ (θ : ℝ≥0), Mechanism.psi T θ = 0 →
      ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
          (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  intro θ hθ
  refine ⟨fun _ => (θ : ℝ), rfl, fun _ _ => θ.coe_nonneg, fun t _ => ?_⟩
  -- `hasDerivWithinAt_const` takes (x) (s) (c): Lean includes section variables
  -- in declaration order across the section (x at :236, s at :237, c at :712),
  -- NOT the order in the theorem's own variable line. (R2 fix.)
  have hc := hasDerivWithinAt_const t (Ici (0 : ℝ)) (θ : ℝ)
  simpa only [Real.toNNReal_coe, hθ, neg_zero] using hc
