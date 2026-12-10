-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.X_mul_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:06:49.688452+00:00
-- url     : https://prove2.me/submissions/4adb73de-e497-4af2-8538-1e40a3fa6745

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply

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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {σ R : Type*} [CommSemiring R]
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (i : σ) (s : σ →₀ ℕ) (q : R) : X i * monomial s q = monomial (s + Finsupp.single i 1) q := by
  rw [show (X i : MvPolynomial σ R) = monomial (Finsupp.single i 1) 1 from rfl, monomial_mul, one_mul, add_comm]
end Formalism.MainNotions.PairMembershipBlocks.Tr
