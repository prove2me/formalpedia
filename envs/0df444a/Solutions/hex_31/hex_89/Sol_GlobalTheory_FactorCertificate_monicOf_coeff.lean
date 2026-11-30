-- Prove2me | solution 1 for GlobalTheory.FactorCertificate.monicOf_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:36.407659+00:00
-- url     : https://prove2.me/submissions/40351330-ffe2-49a1-88ae-f80d9143648e

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FactorCertificate
namespace GlobalTheory.FactorCertificate
theorem _root_.solution {R : Type} [CommRing R] (A : R[X][X]) (hA : A.Monic) {d m : ℕ}
    (hd : A.natDegree = d) (hm : ∀ i, (A.coeff i).natDegree ≤ m) :
    monicOf (fun x : Fin d × Fin (m + 1) => (A.coeff x.1).coeff x.2) = A := by
  subst hd
  conv_rhs => rw [hA.as_sum]
  rw [monicOf, ← Fin.sum_univ_eq_sum_range (fun i => C (A.coeff i) * X ^ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun j => C ((A.coeff i).coeff j) * X ^ j)]
  exact ((A.coeff i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hm i))).symm
end GlobalTheory.FactorCertificate
