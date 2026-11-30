-- Prove2me | solution 1 for GlobalTheory.mem_pow_of_intValuation_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:25:17.83434+00:00
-- url     : https://prove2.me/submissions/7e2d571b-e58f-457a-b2a2-24604f459dae

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) (x : A) (k : ℕ) (h : v.intValuation x = exp (-(k : ℤ))) :
    x ∈ v.asIdeal ^ k ∧ x ∉ v.asIdeal ^ (k + 1) := by
  refine ⟨(v.intValuation_le_pow_iff_mem x k).1 h.le, fun hm => ?_⟩
  have := (v.intValuation_le_pow_iff_mem x (k + 1)).2 hm
  rw [h, exp_le_exp] at this
  push_cast at this; omega
end GlobalTheory
