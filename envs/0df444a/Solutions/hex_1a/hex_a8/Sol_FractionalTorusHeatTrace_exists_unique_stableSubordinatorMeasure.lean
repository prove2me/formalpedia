-- Prove2me | solution 1 for FractionalTorusHeatTrace.exists_unique_stableSubordinatorMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T14:48:12.7934+00:00
-- url     : https://prove2.me/submissions/c5ad1769-5383-4eff-a3f6-dc337a1dabcf

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_d0.hex_bb.Thm_FractionalTorusHeatTrace_eq_of_laplace_eq_of_supported_pos
import Theorems.hex_c4.hex_05.Thm_FractionalTorusHeatTrace_exists_subordinator_laplace_approximants
import Theorems.hex_5c.hex_39.Thm_FractionalTorusHeatTrace_exists_stableSubordinatorMeasure_of_approximants

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem exists_unique_stableSubordinatorMeasure_sketch
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    ∃! μ : Measure ℝ, IsStableSubordinatorMeasure α μ := by
  obtain ⟨μ, hprob, hsupp, hlb, htend⟩ :=
    exists_subordinator_laplace_approximants α hα0 hα2
  obtain ⟨ν, hν⟩ :=
    exists_stableSubordinatorMeasure_of_approximants α hα0 hα2 μ hprob hsupp hlb htend
  refine ⟨ν, hν, fun ν' hν' => ?_⟩
  have := hν'.isProb
  have := hν.isProb
  exact eq_of_laplace_eq_of_supported_pos ν' ν hν'.supported_pos hν.supported_pos
    (fun lam hlam => (hν'.laplace lam hlam).trans (hν.laplace lam hlam).symm)

end FractionalTorusHeatTrace

theorem solution
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    ∃! μ : MeasureTheory.Measure ℝ,
      FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ := by
  exact FractionalTorusHeatTrace.exists_unique_stableSubordinatorMeasure_sketch α hα0 hα2
