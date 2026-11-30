-- Prove2me | solution 1 for Kyprianou.Ch05.creepingSingletonKernelZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:18:52.714078+00:00
-- url     : https://prove2.me/submissions/b0f40800-84ca-4794-bfc9-608686b79bcb

import Theorems.hex_07.hex_9e.Thm_Kyprianou_Ch05_creepingAddGraphNullV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Bound the restricted passage kernel by the full additive graph integral and apply the accepted atomless graph lemma. -/
theorem solution
    (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (hU : ∀ z : ℝ, U {z} = 0) (r x : ℝ) :
    jumpPotentialKernel U Pi r {x - r} (Icc 0 r) = 0 := by
  classical
  unfold jumpPotentialKernel
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∫⁻ v, ∫⁻ j, (if v + j = x then (1 : ENNReal) else 0) ∂Pi ∂U := by
      apply lintegral_mono' Measure.restrict_le_self
      intro v
      apply lintegral_mono' Measure.restrict_le_self
      intro j
      simp only [Set.mem_singleton_iff, Set.mem_Icc]
      split_ifs with h h'
      · exact le_rfl
      · exfalso
        have hh : j - (r-v) = x-r := h.1
        exact h' (by linarith)
      · exact zero_le
      · exact le_rfl
    _ = 0 := creepingAddGraphNullV1 U Pi hU x

