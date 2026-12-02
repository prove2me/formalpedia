-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceBranchInt_hypIncl_tail_599f968dbc3c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:00.599161+00:00
-- url     : https://prove2.me/submissions/a2c68a25-91b0-4f2e-8771-26ea360b039d

import Mathlib
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_01.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StParamChartInt
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_30.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceImmersiveGeneral
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_9a.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBranchInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBranchInt
open ReciprocityTheory.AnForm.A (hypIncl)
namespace GroundTheory.Heights₂.Heights.SliceBranchInt
theorem _root_.solution {d : ℕ} (t : Fin (d + 1) → ℂ) (ht : t 0 = 0) :
    hypIncl (Fin.tail t) = t ∧ ‖Fin.tail t‖ ≤ ‖t‖ := by
  refine ⟨?_, (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => norm_le_pi_norm t j.succ⟩
  rw [hypIncl, ← ht]
  exact Fin.cons_self_tail t
end GroundTheory.Heights₂.Heights.SliceBranchInt
