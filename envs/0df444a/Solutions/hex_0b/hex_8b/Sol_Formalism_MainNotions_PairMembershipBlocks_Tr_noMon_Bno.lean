-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.noMon_Bno
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T12:22:24.298337+00:00
-- url     : https://prove2.me/submissions/95812f85-42e3-49a6-aca3-3514c8404c66

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_ec.hex_48.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_noMon_apply
import Theorems.hex_65.hex_01.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_div_B
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
  (c0 : Fin (r + K))
include hx0
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (b : Fin K) (rho : TL J nL r × Fin (r + K) → ℕ) (mo : TV n' (m + 1) →₀ ℕ)
    (h : rho (x0, Fin.natAdd r b) + 1 = lowP Fr p x0) (hL : InLow Fr p hk nL rho mo) :
    noMon Fr p hk nL (mo + Finsupp.single (aVar Fr hk nL x0 (Fin.natAdd r b)) 1) =
      noMon Fr p hk nL mo + Finsupp.single (x0, b) 1 := by
  ext ⟨x, b'⟩
  rw [noMon_apply, div_B Fr p hk nL hx0 _ rho mo h hL, Finsupp.add_apply, noMon_apply, Finsupp.single_apply]
  congr 1
  by_cases hv : (x0, b) = (x, b')
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hv
    rw [if_pos hv, if_pos (by rw [h1, h2])]
  · rw [if_neg hv, if_neg]
    intro h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact hv (by rw [h1, Fin.natAdd_injective K r h2])
end Formalism.MainNotions.PairMembershipBlocks.Tr
