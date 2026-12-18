-- Prove2me | solution 1 for SparseWinLose.theorem_2_weak
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:24:47.096485+00:00
-- url     : https://prove2.me/submissions/e0cd4b26-0a62-4365-988c-6e48281cdb85

import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Theorems.hex_70.hex_87.Thm_ContiguousCake597_Approximate_eol_reduces_threshold
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_8b.hex_04.Thm_SparseWinLose_threshold_reduces_rebimatrix
import Theorems.hex_4e.hex_5d.Thm_SparseWinLose_rebimatrix_mono

set_option autoImplicit false

theorem solution (ε : ℕ → ℝ) (hε : ∀ m : ℕ, 1 ≤ m → ε m ≤ 1 / (240 * (m : ℝ))) :
    CEPolytopeHard.PPADHard (SparseWinLose.ReBimatrix ε) := by
  intro Q hQ
  have h1 := ContiguousCake597.Approximate.eol_reduces_threshold
  have h2 := SparseWinLose.threshold_reduces_rebimatrix
  have h3 := SparseWinLose.rebimatrix_mono (fun m => 1 / (240 * (m : ℝ))) ε hε
  exact ConstrSOSP.searchReduces_trans _ _ _ hQ.2
    (ConstrSOSP.searchReduces_trans _ _ _ h1
      (ConstrSOSP.searchReduces_trans _ _ _ h2 h3))
