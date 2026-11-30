-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_eventualValue_eq_46f00141f749
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:47.601778+00:00
-- url     : https://prove2.me/submissions/678cc3f8-5c79-42df-a130-507dcec4c89b

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg
theorem _root_.solution {K : Type*} (F : (K → ℤ) → ℤ) (c : ℤ)
    (h : ∀ᶠ m in atTop, F m = c) : GroundTheory.Heights₂.Heights.NumbersDVR.eventualValue F = c := by
  unfold GroundTheory.Heights₂.Heights.NumbersDVR.eventualValue
  have hex : ∃ c, ∀ᶠ m in atTop, F m = c := ⟨c, h⟩
  rw [dif_pos hex]
  obtain ⟨m, h1, h2⟩ := (hex.choose_spec.and h).exists
  rw [← h1, h2]
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg
