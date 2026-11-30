-- Prove2me | solution 1 for GlobalTheory.PolarCompare.abs_qf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:35.08616+00:00
-- url     : https://prove2.me/submissions/7359e2a1-d6c6-4a5a-a02f-ccea02c16681

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_d7.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentG
import Theorems.hex_7c.hex_23.Thm_GlobalTheory_CompactDualQuot_qf_eq_sum
import Theorems.hex_99.hex_cb.Thm_GlobalTheory_CompactDualQuot_sg_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.PolarCompare
namespace GlobalTheory.PolarCompare
theorem _root_.solution {P Q : ℕ} (z : Sp P Q) : |qf z| ≤ (∑ i, ‖z i‖) ^ 2 := by
  rw [qf_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (z i)))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖z i‖)]
  rcases sg_eq i with h | h <;> simp [h]
end GlobalTheory.PolarCompare
