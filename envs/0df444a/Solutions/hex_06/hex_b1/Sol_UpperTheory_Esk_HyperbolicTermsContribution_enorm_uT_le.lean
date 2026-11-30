-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicTermsContribution.enorm_uT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:14:43.10969+00:00
-- url     : https://prove2.me/submissions/e7af990e-bfe2-485c-8b51-738c66a397e4

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_4b.hex_a1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFhyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicTermsContribution
open UpperTheory.Esk
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι]
namespace UpperTheory.Esk.HyperbolicTermsContribution
theorem _root_.solution (D : Dat F I Gf) (k : I → ℕ) (a : ι → Gf) (T : ℝ) (γ : PG F) (y : D.Y) :
    ‖uT D k a T γ y‖ₑ ≤ ‖(D.LamF T γ).indicator (D.kk k a γ) y‖ₑ := by
  unfold uT
  split_ifs <;> simp
end UpperTheory.Esk.HyperbolicTermsContribution
