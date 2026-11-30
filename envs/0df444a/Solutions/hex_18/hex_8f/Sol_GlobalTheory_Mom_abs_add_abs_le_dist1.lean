-- Prove2me | solution 1 for GlobalTheory.Mom.abs_add_abs_le_dist1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:30:26.710116+00:00
-- url     : https://prove2.me/submissions/51f38c97-b66f-41d7-a03a-252fab082653

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
namespace GlobalTheory.Mom
theorem _root_.solution {n : ℕ} (μ lam : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    |μ a - lam a| + |μ b - lam b| ≤ dist1 μ lam := by
  rw [← Finset.sum_pair (f := fun a => |μ a - lam a|) hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
end GlobalTheory.Mom
