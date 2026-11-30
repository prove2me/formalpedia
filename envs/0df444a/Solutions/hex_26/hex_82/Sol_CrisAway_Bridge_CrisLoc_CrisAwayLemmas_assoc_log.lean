-- Prove2me | solution 1 for CrisAway.Bridge.CrisLoc.CrisAwayLemmas.assoc_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:01.453871+00:00
-- url     : https://prove2.me/submissions/da465a6e-5b13-4f6d-ad61-bffee7d7e293

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Theorems.hex_02.hex_9d.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_assoc_pow
import Theorems.hex_9d.hex_d9.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_assoc_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisAway
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisAway.Bridge CrisAway.Bridge.CrisLoc CrisAway.Bridge.CrisLoc.CrisAwayLemmas
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [CharZero R]
namespace CrisAway.Bridge.CrisLoc.CrisAwayLemmas
theorem _root_.solution (η : tateModule p R) :
    Associated (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1)) (Acris.logTeich η) := by
  obtain ⟨l, hl, hl'⟩ := exists_assoc_log (Ainf.teich p η.1)
    (by rw [Ainf.theta_teich]; exact η.2)
  refine Associated.trans ?_ hl'
  obtain ⟨v, hv⟩ := assoc_pow η
  obtain ⟨w, hw⟩ := assoc_pow (η ^ p)
  rw [SubmonoidClass.coe_pow, map_pow, map_pow, ← pow_mul, ← sq, ← hl, ← hv] at hw
  refine ⟨v * w, Acris.p_pow_mul_cancel 2 ?_⟩
  rw [← hw, map_sub, map_one]
  push_cast
  ring
end CrisAway.Bridge.CrisLoc.CrisAwayLemmas
