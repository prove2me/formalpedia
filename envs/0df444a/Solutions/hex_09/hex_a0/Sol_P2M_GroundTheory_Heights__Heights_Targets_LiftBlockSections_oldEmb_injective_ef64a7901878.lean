-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_oldEmb_injective_ef64a7901878
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:42.361247+00:00
-- url     : https://prove2.me/submissions/47692772-4303-46b6-a2a4-aad530fdeade

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
theorem _root_.solution (r : ℕ) : Function.Injective (oldEmb (ι := ι) r) := by
  rintro ⟨k, i⟩ ⟨k', i'⟩ h
  cases h
  rfl
end GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
