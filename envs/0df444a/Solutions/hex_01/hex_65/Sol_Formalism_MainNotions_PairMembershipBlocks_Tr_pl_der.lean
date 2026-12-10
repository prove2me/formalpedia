-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.pl_der
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:26.415083+00:00
-- url     : https://prove2.me/submissions/079fb210-ad48-4f7e-af48-1753376a1396

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_0d.hex_31.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pderiv_mon_succ
import Theorems.hex_78.hex_58.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_double_monomial_apply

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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) {O : Type} [CommRing O] [IsDomain O]
  (hk : m + 1 = r + K) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ)
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution {σ τ Kf : Type} [Field Kf] (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : Kf) (i : σ) :
    pderiv i (mono2 (a + Finsupp.single i 1) b c) = mono2 a b (((a i + 1 : ℕ) : Kf) * c) := by
  rw [double_monomial_apply, pderiv_mon_succ, smul_monomial, nsmul_eq_mul, double_monomial_apply]
end Formalism.MainNotions.PairMembershipBlocks.Tr
