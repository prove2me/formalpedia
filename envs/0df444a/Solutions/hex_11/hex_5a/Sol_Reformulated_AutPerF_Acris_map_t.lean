-- Prove2me | solution 1 for Reformulated.AutPerF.Acris.map_t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:26.723269+00:00
-- url     : https://prove2.me/submissions/84927fdd-8af4-4b73-81b1-98e41ea3cead

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_0e.hex_b1.Thm_Reformulated_AutPerF_Acris_map_logTeich_eq_smul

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
theorem _root_.solution (e : R ≃+* R) :
    Acris.map p (e : R →+* R) (Acris.t p R) = (cyclotomicCharacter R p e : ℤ_[p]) • Acris.t p R :=
  Acris.map_logTeich_eq_smul e _
end Acris
end Reformulated.AutPerF
