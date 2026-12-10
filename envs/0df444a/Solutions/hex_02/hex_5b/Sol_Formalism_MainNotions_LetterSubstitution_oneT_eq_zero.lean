-- Prove2me | solution 1 for Formalism.MainNotions.LetterSubstitution.oneT_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:53.020763+00:00
-- url     : https://prove2.me/submissions/e17b53c5-f7c3-4fa1-9966-bb8f4c8619f9

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_fd.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_MaxTwistDegreePderivLeAddOne
import Definitions.hex_bd.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_SupportSubNuSet
import Theorems.hex_f7.hex_25.Thm_Formalism_MainNotions_LetterSubstitution_coeff_oneT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.LetterSubstitution
theorem _root_.solution (A : Module.End Kf (MvPolynomial τ Kf)) (F : MvPolynomial σ (MvPolynomial τ Kf))
    (h : ∀ mo, A (F.coeff mo) = 0) : oneT A F = 0 := by
  ext mo : 1
  rw [coeff_oneT, h, MvPolynomial.coeff_zero]
end Formalism.MainNotions.LetterSubstitution
