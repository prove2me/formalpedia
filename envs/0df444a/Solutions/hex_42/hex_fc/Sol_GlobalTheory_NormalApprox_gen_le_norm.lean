-- Prove2me | solution 1 for GlobalTheory.NormalApprox.gen_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:03:44.197+00:00
-- url     : https://prove2.me/submissions/33fa1681-8520-4127-b6f3-60d3157c0612

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.NormalApprox
variable {T : Type} [CommRing T]
namespace GlobalTheory.NormalApprox
theorem _root_.solution [IsDomain T] (S : Finset T) : (gen S).toSubring ≤ norm S := by
  intro x hx
  refine ⟨?_, 1, one_mem _, one_ne_zero, by rw [one_mul]; exact hx⟩
  have : x = algebraMap (gen S) T ⟨x, hx⟩ := rfl
  rw [this]; exact isIntegral_algebraMap
end GlobalTheory.NormalApprox
