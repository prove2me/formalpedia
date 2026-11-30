-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:42.770005+00:00
-- url     : https://prove2.me/submissions/377465f3-c3b4-48ef-a8e8-6efa2fa0806c

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution {q : ℕ} (A : Fin (q + 1) → V ≃L[ℝ] V) (i : Fin (q + 1)) :
    LinearMap.det ((A i : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0 :=
  (A i).toLinearEquiv.isUnit_det'.ne_zero
end PositivityTheory.KB.LocalOverlapAverage.SimpM
