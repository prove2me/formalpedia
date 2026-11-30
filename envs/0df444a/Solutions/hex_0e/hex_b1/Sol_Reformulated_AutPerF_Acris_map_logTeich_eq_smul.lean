-- Prove2me | solution 1 for Reformulated.AutPerF.Acris.map_logTeich_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:46:40.497046+00:00
-- url     : https://prove2.me/submissions/877edd68-ff8e-4835-a3cb-49498e36f703

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_13.hex_1f.Thm_Reformulated_AutPerF_tateModule_map_eq_padicPow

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
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
variable [IsDomain R] [ValuationRing R] [IsAlgClosed (FractionRing R)] [CharZero R]
variable (p R)
variable {p R}
namespace Reformulated.AutPerF
namespace Acris
theorem _root_.solution (e : R ≃+* R) (η : tateModule p R) :
    Acris.map p (e : R →+* R) (Acris.logTeich η) =
      (cyclotomicCharacter R p e : ℤ_[p]) • Acris.logTeich η := by
  rw [Acris.map_logTeich, tateModule.map_eq_padicPow, Acris.logTeich_padicPow_eq_smul]
end Acris
end Reformulated.AutPerF
