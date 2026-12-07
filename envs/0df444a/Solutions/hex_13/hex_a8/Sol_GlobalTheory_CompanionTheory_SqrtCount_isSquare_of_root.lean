-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SqrtCount.isSquare_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:21.920018+00:00
-- url     : https://prove2.me/submissions/a438f9a5-a03d-4cd1-adc6-4fc6660cb203

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi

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
theorem _root_.solution {p : ℕ} {j : ℕ} {n : ℤ} (x : ZMod (p ^ (j + 1)))
    (hx : x ^ 2 = (n : ZMod (p ^ (j + 1)))) : IsSquare (n : ZMod p) := by
  have hd : p ∣ p ^ (j + 1) := dvd_pow_self p (Nat.succ_ne_zero j)
  let φ := ZMod.castHom hd (ZMod p)
  refine ⟨φ x, ?_⟩
  rw [← sq, ← map_pow, hx, map_intCast]
end GlobalTheory.CompanionTheory.SqrtCount
