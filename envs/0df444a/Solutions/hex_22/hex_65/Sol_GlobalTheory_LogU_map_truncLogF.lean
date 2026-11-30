-- Prove2me | solution 1 for GlobalTheory.LogU.map_truncLogF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:03:45.816922+00:00
-- url     : https://prove2.me/submissions/7ee67401-0e46-40b5-b3be-87e75739dd7a

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogU
namespace GlobalTheory.LogU
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℕ) (u : R) :
    f (truncLogF n u) = truncLogF n (f u) := by
  simp [truncLogF, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
end GlobalTheory.LogU
