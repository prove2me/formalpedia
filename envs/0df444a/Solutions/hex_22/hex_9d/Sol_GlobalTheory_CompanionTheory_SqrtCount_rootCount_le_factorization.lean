-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.rootCount_le_factorization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:24.957629+00:00
-- url     : https://prove2.me/submissions/92ffeaac-ccc4-499c-b0e3-6ecac82d0bd5

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
import Theorems.hex_9b.hex_37.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount
namespace GlobalTheory.CompanionTheory.SqrtCount
theorem _root_.solution {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {n : ℤ} (hn : n ≠ 0)
    (j : ℕ) : rootCount n (p ^ j) ≤ 2 * p ^ n.natAbs.factorization p := by
  refine rootCount_le hodd n _ j ?_
  intro h
  have hp : p.Prime := Fact.out
  refine Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hn) hp ?_
  rw [← Int.natCast_dvd]
  exact_mod_cast h
end GlobalTheory.CompanionTheory.SqrtCount
