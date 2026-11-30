-- Prove2me | solution 1 for Reformulated.AutPerF.tateModule.map_eq_padicPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:53:47.061559+00:00
-- url     : https://prove2.me/submissions/81ef5608-3129-4933-8756-dd58f65fef3d

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_93.hex_2e.Thm_Reformulated_AutPerF_tateModule_map_eq_padicPow_cyclotomicCharacter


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
namespace tateModule
theorem _root_.solution (e : R ≃+* R) (η : tateModule p R) :
    tateModule.map p (e : R →+* R) η = padicPow η (cyclotomicCharacter R p e) :=
  Subtype.ext (tateModule.map_eq_padicPow_cyclotomicCharacter e η)
end tateModule
end Reformulated.AutPerF
