-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_ssum_transform_ea7455d67ccd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:17:44.340431+00:00
-- url     : https://prove2.me/submissions/1a777093-12d9-485a-aa62-94ca4d55e78f

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart
import Theorems.hex_8b.hex_57.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_s_transform_d58c267dd148

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
variable {D : ℕ}
variable (X : EmbDatum D)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
theorem _root_.solution (Z : ZeroDatum X) (j c : Fin X.A.n) (x : X.U)
    (hx : x ∈ (X.A.chart j).source ∩ (X.A.chart c).source) :
    ∑ i, ‖Z.s i j x‖ ^ 2 = ‖X.L.g j c x‖ ^ 2 * ∑ i, ‖Z.s i c x‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s_transform X Z i j c x hx, norm_mul, mul_pow]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
