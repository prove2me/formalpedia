-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ExplZeta.LeftShift.integral_exp_quarter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:49:47.18739+00:00
-- url     : https://prove2.me/submissions/724820f7-460d-43dc-900c-7ae30a1b2c5d

import Mathlib
import Definitions.hex_31.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralLeftVerticalLineBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExplZeta GlobalTheory.CompanionTheory.ExplZeta.LeftShift
theorem solution {R : ℝ} :
    ∫ σ : ℝ in (-R)..(-(1 / 2)), Real.exp (σ / 4)
      = 4 * (Real.exp (-(1 / 2) / 4) - Real.exp (-R / 4)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
