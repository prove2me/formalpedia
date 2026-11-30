-- Prove2me | solution 1 for SphereOddDegree.pow_top_ne_zero_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:39:09.486425+00:00
-- url     : https://prove2.me/submissions/c5408b0e-266d-46a4-9747-df421807c38c

import Definitions.hex_3b.hex_52.Def_NRR_OddSphereDegree_RPnCohomologyRingModel
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Theorems.hex_4d.hex_78.Thm_SphereOddDegree_pow_eq_zero_iff_of_ringEquiv

set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    (e : R ≃+* RPnCohomologyRingModel n) {a : R} (ha : e a = modelAlpha n) :
    a ^ n ≠ 0 := by
  rw [Ne, pow_eq_zero_iff_of_ringEquiv e ha]; omega
end SphereOddDegree
