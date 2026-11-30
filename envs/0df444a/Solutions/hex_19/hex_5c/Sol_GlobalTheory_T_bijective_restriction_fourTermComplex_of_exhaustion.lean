-- Prove2me | solution 1 for GlobalTheory.T.bijective_restriction_fourTermComplex_of_exhaustion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:21:06.680338+00:00
-- url     : https://prove2.me/submissions/ac13502d-e7bb-4fe8-b605-681e01b7ee1b

import Mathlib
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_82.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustionStatement
import Theorems.hex_f3.hex_b8.Thm_GlobalTheory_CxTowerTwo_tower_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (D : Type) [Category.{0} D] (K : Cx C) (P : ℕ → ObjectProperty C) (ℓ : D ⥤ C) (N₀ : ℕ), (∀ m n T, m ≤ n → P m T → P n T) → (∀ T, ∃ n, P n T) → (∀ N, N₀ ≤ N → ∃ h : ∀ U, P N (ℓ.obj U), ((K.res (P N).ι).resMap ((P N).lift ℓ h)).Bij) → Function.Bijective (K.resMap ℓ).h2 := by
  first | exact @GlobalTheory.CxTowerTwo.tower_two | exact GlobalTheory.CxTowerTwo.tower_two | (intros; apply GlobalTheory.CxTowerTwo.tower_two <;> assumption)
end _root_.GlobalTheory.T
