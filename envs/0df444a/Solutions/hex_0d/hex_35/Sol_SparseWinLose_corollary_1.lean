-- Prove2me | solution 1 for SparseWinLose.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:33.581391+00:00
-- url     : https://prove2.me/submissions/80e1001a-dd42-49a6-8953-8c77a1a55f0e

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_9e.hex_18.Thm_SparseWinLose_theorem_6
import Theorems.hex_bc.hex_23.Thm_SparseWinLose_wsne_reduces_ne

set_option autoImplicit false

theorem solution : ∃ c : ℕ, CEPolytopeHard.PPADHard (SparseWinLose.SparseWinLoseNE c) := by
  obtain ⟨c, hc⟩ := SparseWinLose.theorem_6
  exact ⟨2 * c + 3, fun Q hQ =>
    ConstrSOSP.searchReduces_trans _ _ _ (hc Q hQ) (SparseWinLose.wsne_reduces_ne c)⟩
