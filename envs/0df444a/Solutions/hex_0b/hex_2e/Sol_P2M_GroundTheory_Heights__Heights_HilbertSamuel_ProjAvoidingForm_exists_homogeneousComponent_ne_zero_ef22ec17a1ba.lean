-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_exists_homogeneousComponent_ne_zero_ef22ec17a1ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:28:43.54813+00:00
-- url     : https://prove2.me/submissions/ae9ed20a-d9db-414a-9534-b953c741ecf7

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
theorem _root_.solution {σ : Type} {G : MvPolynomial σ ℚ} (hG : G ≠ 0) :
    ∃ d, homogeneousComponent d G ≠ 0 := by
  by_contra h
  push Not at h
  apply hG
  rw [← sum_homogeneousComponent G]
  exact Finset.sum_eq_zero fun d _ => h d
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
