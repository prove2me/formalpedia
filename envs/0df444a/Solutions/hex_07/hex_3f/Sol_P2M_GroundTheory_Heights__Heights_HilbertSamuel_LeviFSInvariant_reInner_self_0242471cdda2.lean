-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_self_0242471cdda2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:08.757516+00:00
-- url     : https://prove2.me/submissions/91c35347-86f3-4221-b98c-4723c400b1fb

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
import Theorems.hex_6a.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_apply_02b92217b0c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
theorem _root_.solution (a : J → ℂ) : reInner a a = sqSum a := by
  simp only [reInner_apply, sqSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
end GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
