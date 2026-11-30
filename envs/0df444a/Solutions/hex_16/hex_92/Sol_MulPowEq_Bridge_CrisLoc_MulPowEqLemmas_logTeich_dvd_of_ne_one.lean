-- Prove2me | solution 1 for MulPowEq.Bridge.CrisLoc.MulPowEqLemmas.logTeich_dvd_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:23:02.079043+00:00
-- url     : https://prove2.me/submissions/64013e85-2f7f-41c8-adc4-4995865029cb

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
import Theorems.hex_4d.hex_e9.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_logTeich_dvd
import Theorems.hex_90.hex_e6.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_log_linear
import Theorems.hex_cc.hex_53.Thm_Reformulated_AutPerF_IsPrimitive_padicPow_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulPowEq
open Ideal Reformulated.AutPerF
open scoped Nat
open MulPowEq.Bridge MulPowEq.Bridge.CrisLoc MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
theorem _root_.solution [IsDomain R] {ε : tateModule p R} (hε : IsPrimitive ε)
    (η : tateModule p R) (hη : η ≠ 1) :
    Acris.logTeich ε ∣ algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1) := by
  obtain ⟨a, rfl⟩ := hε.padicPow_surjective η
  have ha : a ≠ 0 := by rintro rfl; exact hη (tateModule.padicPow_zero ε)
  have h1 := logTeich_dvd ((hε.padicPow_iff (PadicInt.unitCoeff ha)).2 (Units.isUnit _))
  rw [log_linear] at h1
  refine ((dvd_mul_left _ _).trans h1).trans ?_
  conv_rhs => rw [PadicInt.unitCoeff_spec ha, tateModule.padicPow_mul, ← Nat.cast_pow,
    tateModule.padicPow_natCast, SubmonoidClass.coe_pow, map_pow, map_sub, map_one, map_pow]
  exact sub_one_dvd_pow_sub_one _ _
end MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
