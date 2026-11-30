-- Prove2me | solution 1 for SphereOddDegree.pow_succ_eq_zero_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:38:16.579564+00:00
-- url     : https://prove2.me/submissions/297bd831-cab0-419a-ad83-342a0ed77400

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
    a ^ (n + 1) = 0 :=
  (pow_eq_zero_iff_of_ringEquiv e ha (n + 1)).2 le_rfl
end SphereOddDegree
