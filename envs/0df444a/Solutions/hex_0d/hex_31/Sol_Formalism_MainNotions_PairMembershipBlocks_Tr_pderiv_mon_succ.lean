-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.pderiv_mon_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T06:07:09.194458+00:00
-- url     : https://prove2.me/submissions/9fecbd51-4b14-41b7-be10-7e7490e1c76a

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
theorem _root_.solution (i : σ) (s : σ →₀ ℕ) (q : R) :
    pderiv i (monomial (s + Finsupp.single i 1) q) = monomial s ((s i + 1) • q) := by
  rw [pderiv_monomial, add_tsub_cancel_right, nsmul_eq_mul, mul_comm, Finsupp.add_apply, Finsupp.single_eq_same]
end Formalism.MainNotions.PairMembershipBlocks.Tr
