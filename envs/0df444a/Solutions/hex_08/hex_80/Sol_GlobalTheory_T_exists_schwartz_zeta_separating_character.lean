-- Prove2me | solution 1 for GlobalTheory.T.exists_schwartz_zeta_separating_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:47:28.327505+00:00
-- url     : https://prove2.me/submissions/a03450bd-411d-44e8-9fcf-3879e60fef3c

import Mathlib
import Definitions.hex_5e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_f5.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacterStatement
import Theorems.hex_1b.hex_86.Thm_GlobalTheory_CompanionTheory_GaussLam_TestFn_exists_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (η : Fˣ →* ℂˣ), Continuous η → ∀ t : Fˣ, η t = -1 → ∃ g : F → ℂ, g ∈ schwartzBruhat F ∧ g 0 = 0 ∧ localZeta g 1 (1 / 2) = 0 ∧ localZeta g η (1 / 2) ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.GaussLam.TestFn.exists_test | exact GlobalTheory.CompanionTheory.GaussLam.TestFn.exists_test | (intros; apply GlobalTheory.CompanionTheory.GaussLam.TestFn.exists_test <;> assumption)
end _root_.GlobalTheory.T
