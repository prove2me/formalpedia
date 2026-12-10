-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.mul_Bno_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:18:31.902715+00:00
-- url     : https://prove2.me/submissions/003d3fdb-c941-44b5-a5a3-03275d78cd53

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_39.hex_46.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_X_mul_mon
import Theorems.hex_ee.hex_51.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inBlock_iff
import Theorems.hex_6e.hex_11.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inLow_B
import Theorems.hex_0b.hex_8b.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_noMon_Bno
import Theorems.hex_bf.hex_97.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_sum_add_single
import Theorems.hex_32.hex_82.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_levImg_monomial
import Theorems.hex_08.hex_56.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_upd_back
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add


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
  {x0 : TL J nL r} (hx0 : ∀ x', posOf n' (posTL Fr x') = posOf n' (posTL Fr x0) → x' = x0)
include hx0
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
theorem _root_.solution (hp : 0 < p) (b : Fin K) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, Fin.natAdd r b) = 0) (hd : dNo x0 = 0) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    levImg Fr p hk nL rho dPl dNo (X (aVar Fr hk nL x0 (Fin.natAdd r b)) * F) = 0 := by
  have hP : 0 < lowP Fr p x0 := pow_pos hp _
  induction F using MvPolynomial.induction_on' with
  | monomial mo c =>
    rw [X_mul_mon, levImg_monomial, if_neg]
    rintro ⟨hL, hB⟩
    have hs : Function.update rho (x0, Fin.natAdd r b) (lowP Fr p x0 - 1) (x0, Fin.natAdd r b) + 1 = lowP Fr p x0 := by
      rw [Function.update_self]; omega
    have hiff := inLow_B Fr p hk nL hx0 (Fin.natAdd r b)
      (Function.update rho (x0, Fin.natAdd r b) (lowP Fr p x0 - 1)) mo hs
    rw [← h, upd_back] at hiff
    have hL' := hiff.2 hL
    rw [inBlock_iff, noMon_Bno Fr p hk nL hx0 b _ mo hs hL'] at hB
    have h1 := hB.2 x0
    rw [sum_add_single, if_pos rfl, hd] at h1
    omega
  | add F G hF hG => rw [mul_add, levImg_add, hF, hG, add_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
