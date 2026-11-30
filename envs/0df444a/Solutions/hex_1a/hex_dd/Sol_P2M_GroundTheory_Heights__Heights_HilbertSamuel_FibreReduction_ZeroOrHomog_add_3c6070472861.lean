-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:32.814208+00:00
-- url     : https://prove2.me/submissions/5198dd26-ead6-4f03-b983-d83bd6c84c4b

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_b7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
namespace ZeroOrHomog
theorem _root_.solution {c : K → ℤ} {F G : MRingOver ℤ ι} (hF : ZeroOrHomog c F) (hG : ZeroOrHomog c G) : ZeroOrHomog c (F + G) := by
  rcases hF with rfl | ⟨hc, hF⟩
  · rwa [zero_add]
  rcases hG with rfl | ⟨-, hG⟩
  · rw [add_zero]; exact Or.inr ⟨hc, hF⟩
  exact Or.inr ⟨hc, GenOnFibres.homog_add hF hG⟩
end ZeroOrHomog
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
