-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_eventualValue_nonneg_9575156215fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:06:43.823755+00:00
-- url     : https://prove2.me/submissions/9add0a2a-3df6-44d6-ba4c-a849d63f52c2

import Mathlib
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_07.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMultiDegreePositive
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Definitions.hex_5f.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntersectionRecursion
import Definitions.hex_8f.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegAmple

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple
open GroundTheory.Heights₂.Heights.NumbersDVR
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple
theorem _root_.solution {K : Type} [Fintype K] (f : (K → ℤ) → ℤ) (hf : ∀ m, 0 ≤ f m) :
    0 ≤ eventualValue f := by
  unfold eventualValue
  split_ifs with h
  · obtain ⟨m, hm⟩ := h.choose_spec.exists
    rw [← hm]
    exact hf m
  · exact le_rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple
