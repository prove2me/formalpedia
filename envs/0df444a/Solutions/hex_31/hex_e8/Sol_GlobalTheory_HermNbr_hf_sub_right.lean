-- Prove2me | solution 1 for GlobalTheory.HermNbr.hf_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:07:25.840342+00:00
-- url     : https://prove2.me/submissions/e206c3ed-c46a-437e-88fc-d458052ba298

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
open scoped BigOperators
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
namespace GlobalTheory.HermNbr
namespace _root_.GlobalTheory.HermNbr
theorem _root_.solution (cK : K ≃+* K) (J : Matrix (Fin r) (Fin r) K)
    (x y z : Fin r → K) :
    _root_.GlobalTheory.HermNbr.hf cK J x (y - z) =
      _root_.GlobalTheory.HermNbr.hf cK J x y - _root_.GlobalTheory.HermNbr.hf cK J x z := by
  simp only [_root_.GlobalTheory.HermNbr.hf, Matrix.mulVec_sub, dotProduct, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib]
end _root_.GlobalTheory.HermNbr
end GlobalTheory.HermNbr
