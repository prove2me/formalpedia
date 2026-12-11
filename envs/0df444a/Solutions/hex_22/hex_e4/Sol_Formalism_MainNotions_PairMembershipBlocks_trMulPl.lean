-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.trMulPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:45.013264+00:00
-- url     : https://prove2.me/submissions/9e94b520-98f2-404c-a924-0c5d7fdf511b

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Theorems.hex_fc.hex_28.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_plVar_eq
import Theorems.hex_69.hex_d6.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_levImg_empty
import Theorems.hex_54.hex_df.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_mul_A
import Theorems.hex_a7.hex_e8.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_mul_Bpl
import Theorems.hex_08.hex_56.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_upd_back
import Theorems.hex_64.hex_4d.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_mul_Bpl_zero
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key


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
namespace Formalism.MainNotions.PairMembershipBlocks.Tr
namespace _root_.Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution : TrMulPl := by
  intro p _ n' r K m _ O _ _ hk Fr J _ nL x0 hx0 a rho dPl dNo F
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hP : 0 < lowP Fr p x0 := pow_pos hp _
  rw [plVar_eq]
  by_cases h0 : rho (x0, Fin.castAdd K a) = 0
  · by_cases hd : dPl x0 = 0
    · refine ⟨0, 0, rho, rho, fun _ => rfl, ?_⟩
      rw [mul_Bpl_zero Fr p hk nL hx0 hp a rho dPl dNo h0 hd F, zero_smul, zero_smul, add_zero]
    · refine ⟨0, 1, rho, Function.update rho (x0, Fin.castAdd K a) (lowP Fr p x0 - 1), fun h => absurd h hd, ?_⟩
      have hs : Function.update rho (x0, Fin.castAdd K a) (lowP Fr p x0 - 1) (x0, Fin.castAdd K a) + 1 = lowP Fr p x0 := by
        rw [Function.update_self]; omega
      have key := mul_Bpl Fr p hk nL hx0 a (Function.update rho (x0, Fin.castAdd K a) (lowP Fr p x0 - 1))
        (Function.update dPl x0 (dPl x0 - 1)) dNo hs F
      have e1 : Function.update (Function.update rho (x0, Fin.castAdd K a) (lowP Fr p x0 - 1)) (x0, Fin.castAdd K a) 0 = rho := by
        have := upd_back rho (x0, Fin.castAdd K a) (lowP Fr p x0 - 1)
        rwa [h0] at this
      have e2 : Function.update (Function.update dPl x0 (dPl x0 - 1)) x0
          (Function.update dPl x0 (dPl x0 - 1) x0 + 1) = dPl := by
        rw [Function.update_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)]
        exact upd_back dPl x0 _
      rw [e1, e2] at key
      rw [key, zero_smul, zero_add, one_smul]
  · by_cases hlt : rho (x0, Fin.castAdd K a) < lowP Fr p x0
    · refine ⟨1, 0, Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) - 1), rho, fun _ => rfl, ?_⟩
      have hs : Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) - 1) (x0, Fin.castAdd K a) + 1 < lowP Fr p x0 := by
        rw [Function.update_self]; omega
      have key := mul_A Fr p hk nL hx0 (Fin.castAdd K a) (Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) - 1)) dPl dNo hs F
      have e1 : Function.update (Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) - 1)) (x0, Fin.castAdd K a)
          (Function.update rho (x0, Fin.castAdd K a) (rho (x0, Fin.castAdd K a) - 1) (x0, Fin.castAdd K a) + 1) = rho := by
        rw [Function.update_self, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
        exact upd_back rho (x0, Fin.castAdd K a) _
      rw [e1] at key
      rw [key, one_smul, zero_smul, add_zero]
    · refine ⟨0, 0, rho, rho, fun _ => rfl, ?_⟩
      rw [levImg_empty Fr p hk nL hp rho dPl dNo x0 (Fin.castAdd K a) (by omega), zero_smul, zero_smul, add_zero]
end _root_.Formalism.MainNotions.PairMembershipBlocks
end Formalism.MainNotions.PairMembershipBlocks.Tr
