-- Prove2me | solution 1 for GlobalTheory.T.halfPeterssonIntegral_self_ne_zero_cuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:05:49.019888+00:00
-- url     : https://prove2.me/submissions/58439bf1-6afd-48de-b046-b9163a7db9c7

import Mathlib
import Definitions.hex_ed.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralSelfNeZeroCuspForm
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_92.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralSelfNeZeroCuspFormStatement
import Theorems.hex_e7.hex_da.Thm_GlobalTheory_EisM_PetPos_pet_self_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k L N : ℕ) (ε : DirichletCharacter ℂ N) (ρ : ℍ → ℝ) (h : ℕ → ℂ), 1 ≤ k → 0 < L → N ∣ L → Wt L ρ → CF k L (ch ε) h → h ≠ 0 → pet k ρ (qs h) (qs h) ≠ 0 := by
  first | exact @GlobalTheory.EisM.PetPos.pet_self_ne_zero | exact GlobalTheory.EisM.PetPos.pet_self_ne_zero | (intros; apply GlobalTheory.EisM.PetPos.pet_self_ne_zero <;> assumption)
end _root_.GlobalTheory.T
