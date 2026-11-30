-- Prove2me | solution 1 for BookProof.NavierStokesFlow.HermiteFarisLavine.commForm_testState
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T23:39:23.204305+00:00
-- url     : https://prove2.me/submissions/91acbb50-341c-4475-88cc-e35e415a1a1e

-- Generated from ChapterNavierStokesHermiteFarisLavine.lean — solution of BookProof.NavierStokesFlow.HermiteFarisLavine.commForm_testState
import Mathlib
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Theorems.hex_f7.hex_54.Thm_BookProof_NavierStokesFlow_HermiteFarisLavine_hasSum_commForm
import Theorems.hex_58.hex_b6.Thm_BookProof_NavierStokesFlow_HermiteFarisLavine_testState_coe
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_65.hex_6c.Def_ChapterNavierStokesFockManyMode
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.HermiteFarisLavine



open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato

variable {κ : ℝ}
variable {x : maxDom (oscSymbol κ)}

set_option maxHeartbeats 1000000 in
theorem solution (hκ : 0 ≤ κ) :
    commForm (nsH κ hκ) (diagMax (oscSymbol κ)) (testState κ) = 8 * κ * amp κ 0 := by

  have hcs := hasSum_commForm hκ (testState κ)
  have hsingle : HasSum (fun n => 8 * κ * (amp κ n
      * ((starRingEnd ℂ) (((testState κ : L2I ℕ) : ℕ → ℂ) n)
        * ((testState κ : L2I ℕ) : ℕ → ℂ) (n + 2)).re)) (8 * κ * (amp κ 0
      * ((starRingEnd ℂ) (((testState κ : L2I ℕ) : ℕ → ℂ) 0)
        * ((testState κ : L2I ℕ) : ℕ → ℂ) (0 + 2)).re)) := by
    refine hasSum_single 0 fun n hn => ?_
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · exact absurd rfl hn
      · simp [testState_coe]
      · simp [testState_coe]
    · have h1 : ((testState κ : L2I ℕ) : ℕ → ℂ) n = 0 := by
        rw [testState_coe]
        have : n ≠ 0 := by omega
        have : n ≠ 2 := by omega
        simp [*]
      simp [h1]
  rw [hcs.unique hsingle]
  simp [testState_coe]
