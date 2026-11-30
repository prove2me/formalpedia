-- Prove2me | solution 1 for UpperTheory.V.Bern.den_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:09.016034+00:00
-- url     : https://prove2.me/submissions/41afaa3e-d72a-42de-8afd-87018d373d7a

import Mathlib
import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar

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
open UpperTheory UpperTheory.V UpperTheory.V.Bern
namespace UpperTheory.V.Bern
theorem _root_.solution {M N : ℕ} (h : M ∣ N) (k : ℕ) : den M k ∣ den N k := by
  unfold den
  exact Nat.mul_dvd_mul_right h _
end UpperTheory.V.Bern
