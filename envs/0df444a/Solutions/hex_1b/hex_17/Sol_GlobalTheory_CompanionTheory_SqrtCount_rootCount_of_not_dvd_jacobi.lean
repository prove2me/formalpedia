-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.rootCount_of_not_dvd_jacobi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:24.016361+00:00
-- url     : https://prove2.me/submissions/f08577f1-cd33-4a23-8959-f05189deb479

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
import Theorems.hex_d3.hex_9a.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_of_not_dvd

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
theorem _root_.solution {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) (j : ℕ) :
    (rootCount n (p ^ (j + 1)) : ℤ) = 1 + jacobiSym n p := by
  rw [rootCount_of_not_dvd hodd hn, jacobiSym.legendreSym.to_jacobiSym]
end GlobalTheory.CompanionTheory.SqrtCount
