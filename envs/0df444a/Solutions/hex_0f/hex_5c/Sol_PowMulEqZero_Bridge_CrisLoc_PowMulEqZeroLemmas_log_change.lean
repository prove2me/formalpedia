-- Prove2me | solution 1 for PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas.log_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:51:31.210864+00:00
-- url     : https://prove2.me/submissions/a7aee451-3378-4eaa-ad41-7cdeb91ea339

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
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
import Theorems.hex_94.hex_3f.Thm_Reformulated_AutPerF_Acris_logTeich_pow
import Theorems.hex_08.hex_af.Thm_Reformulated_AutPerF_Bcris_logTeich_mul
import Theorems.hex_ae.hex_8f.Thm_Reformulated_AutPerF_Bcris_logTeich_pow
import Theorems.hex_56.hex_38.Thm_Reformulated_AutPerF_tateModule_exists_padicPow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowMulEqZero
open Ideal Reformulated.AutPerF
open scoped Nat
open PowMulEqZero.Bridge PowMulEqZero.Bridge.CrisLoc PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
theorem _root_.solution [IsDomain R] (e : tateModule p R) {ε : tateModule p R} (hε : IsPrimitive ε)
    {z : Acris p R} (hz : Acris.logTeich ε * z = 0) : Acris.logTeich e * z = 0 := by
  obtain ⟨a, rfl⟩ := hε.padicPow_surjective e
  refine Acris.eq_zero_of_forall_dvd fun k => ?_
  obtain ⟨η, hη⟩ := tateModule.exists_padicPow_eq ε
    (Ideal.mem_span_singleton.1 (PadicInt.appr_spec k a))
  refine ⟨Acris.logTeich η * z, ?_⟩
  rw [hη, Acris.logTeich_mul, Acris.logTeich_pow, Acris.logTeich_pow]
  push_cast
  linear_combination (a.appr k : Acris p R) * hz
end PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
