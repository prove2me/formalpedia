-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.isUnitri_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:30:43.106049+00:00
-- url     : https://prove2.me/submissions/fa2188a2-29da-4a50-b397-a1ea02e56c65

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution {A B : Matrix (Fin k) (Fin k) F} (hA : IsUnitri A) (hB : IsUnitri B) :
    IsUnitri (A * B) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l < i
    · rw [hA.1 i l hl, zero_mul]
    · rw [hB.1 l j (lt_of_lt_of_le hij (not_lt.mp hl)), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, mul_one]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hA.1 i l h, zero_mul]
      · rw [hB.1 l i h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
end Formalism.MainNotions.Gaps.MI
