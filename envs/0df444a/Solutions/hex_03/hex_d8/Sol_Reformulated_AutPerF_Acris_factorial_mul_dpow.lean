-- Prove2me | solution 1 for Reformulated.AutPerF.Acris.factorial_mul_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:15.113951+00:00
-- url     : https://prove2.me/submissions/025591bd-b811-49bb-b5dd-bbda87a2e2bc

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v w
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
variable [IsDomain R] [CharZero R] [IsDomain S] [CharZero S]
open Reformulated.AutPerF.Acris
namespace Reformulated.AutPerF.Acris
theorem _root_.solution (hθ : Function.Surjective (Ainf.theta p R)) (n : ℕ) {x : Acris p R}
    (hx : theta p R x = 0) : (n ! : Acris p R) * (dividedPowers hθ).dpow n x = x ^ n :=
  DividedPowers.factorial_mul_dpow_eq_pow _ hx
end Reformulated.AutPerF.Acris
