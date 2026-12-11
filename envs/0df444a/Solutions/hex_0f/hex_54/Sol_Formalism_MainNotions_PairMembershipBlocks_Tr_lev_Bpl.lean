-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Tr.lev_Bpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:58:33.116658+00:00
-- url     : https://prove2.me/submissions/429f9434-3276-42aa-9dde-92d708b92131

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_6e.hex_11.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_inLow_B
import Theorems.hex_db.hex_52.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_plMon_Bpl
import Theorems.hex_f0.hex_65.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_noMon_Bpl
import Theorems.hex_32.hex_82.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_levImg_monomial
import Theorems.hex_9d.hex_94.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_pl_mul
import Theorems.hex_75.hex_6a.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_block_Bpl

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
theorem _root_.solution (a : Fin r) (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ)
    (h : rho (x0, Fin.castAdd K a) + 1 = lowP Fr p x0) (mo : TV n' (m + 1) →₀ ℕ) (c : KK O) :
    levImg Fr p hk nL (Function.update rho (x0, Fin.castAdd K a) 0) (Function.update dPl x0 (dPl x0 + 1)) dNo
        (monomial (mo + Finsupp.single (aVar Fr hk nL x0 (Fin.castAdd K a)) 1) c) =
      X (x0, a) * levImg Fr p hk nL rho dPl dNo (monomial mo c) := by
  rw [levImg_monomial, levImg_monomial]
  have hiff := inLow_B Fr p hk nL hx0 (Fin.castAdd K a) rho mo h
  by_cases hL : InLow Fr p hk nL rho mo
  · have hB := block_Bpl Fr p hk nL hx0 a rho dPl dNo h mo hL
    by_cases hBl : InBlock Fr p hk nL dPl dNo mo
    · rw [if_pos ⟨hiff.1 hL, hB.2 hBl⟩, if_pos ⟨hL, hBl⟩, plMon_Bpl Fr p hk nL hx0 a rho mo h hL,
        noMon_Bpl Fr p hk nL hx0 a rho mo h hL, pl_mul]
    · rw [if_neg (fun hh => hBl (hB.1 hh.2)), if_neg (fun hh => hBl hh.2), mul_zero]
  · rw [if_neg (fun hh => hL (hiff.2 hh.1)), if_neg (fun hh => hL hh.1), mul_zero]
end Formalism.MainNotions.PairMembershipBlocks.Tr
