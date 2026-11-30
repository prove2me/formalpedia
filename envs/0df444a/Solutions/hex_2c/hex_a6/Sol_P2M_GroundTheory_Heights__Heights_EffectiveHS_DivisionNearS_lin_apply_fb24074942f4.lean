-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionNearS_lin_apply_fb24074942f4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:37.248941+00:00
-- url     : https://prove2.me/submissions/1d2a7fa1-6653-4f0b-890f-529e63c7f63e

import Mathlib
import Definitions.hex_6b.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionSkodaStep
import Definitions.hex_4e.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtNonIntChart
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_28.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSLocal
import Definitions.hex_0a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionNearSChart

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
theorem _root_.solution (a : Fin X.N → ℂ) (j : Fin X.A.n) (x : X.U) :
    lin X.e a j x = ∑ k, a k * X.e k j x := by
  simp [lin, Finset.sum_apply]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionNearS
