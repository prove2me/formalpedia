-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.cyc_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:37:56.196158+00:00
-- url     : https://prove2.me/submissions/00f24b1a-4e86-42b1-8e86-fd94662c2cfa

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
import Theorems.hex_3e.hex_49.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_isTournament_standard
import Theorems.hex_27.hex_62.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_cyc_eq
import Theorems.hex_c4.hex_55.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_cyc_le
import Theorems.hex_5d.hex_75.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_cyclic_standard_tournament

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
theorem _root_.solution {t : Fin n → Fin n → ℝ} (h : IsT t) (a b c : Fin n) : cyc t a b c ≤ cyc t0 a b c := by
  by_cases hab : a = b
  · subst hab; rw [cyc_eq h, cyc_eq isTournament_standard]
  by_cases hbc : b = c
  · subst hbc
    have e : ∀ t : Fin n → Fin n → ℝ, cyc t a b b = cyc t b b a := fun t => by unfold cyc; ring
    rw [e, e, cyc_eq h, cyc_eq isTournament_standard]
  by_cases hca : c = a
  · subst hca
    have e : ∀ t : Fin n → Fin n → ℝ, cyc t c b c = cyc t c c b := fun t => by unfold cyc; ring
    rw [e, e, cyc_eq h, cyc_eq isTournament_standard]
  rw [cyclic_standard_tournament hab hbc hca]
  exact cyc_le h hab hbc hca
end GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
