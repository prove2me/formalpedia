-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_derivative_identified_on_positive_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:26:25.037483+00:00
-- url     : https://prove2.me/submissions/eed031b2-97b6-4483-9a7b-6d03ec901563

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (A B : ℝ → ℝ) (a b φ : ℝ) (hφ : 0 < φ)
    (hEq : ∀ t : ℝ, 0 ≤ t → t < φ → A t = B t)
    (hA : HasDerivWithinAt A a (Ici 0) 0)
    (hB : HasDerivWithinAt B b (Ici 0) 0) : a = b := by
  have H : A =ᶠ[𝓝[Ici (0 : ℝ)] 0] B := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hφ)]
      with t ht htφ using hEq t ht htφ
  have HA : HasDerivWithinAt B a (Ici 0) 0 :=
    hA.congr_of_eventuallyEq H.symm (hEq 0 le_rfl hφ).symm
  exact (HA.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hB.derivWithin (uniqueDiffWithinAt_Ici 0))
