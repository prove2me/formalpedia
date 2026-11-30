-- Prove2me | solution 1 for CrisAway.Bridge.CrisLoc.CrisAwayLemmas.assoc_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:25:42.26816+00:00
-- url     : https://prove2.me/submissions/279a80b2-f9d5-4e23-b4da-2ab1be58d537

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
import Theorems.hex_de.hex_0c.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_binom
import Theorems.hex_69.hex_dc.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_mem_jac
import Theorems.hex_52.hex_7e.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_pow
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_10.hex_c4.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_pow_eq_p_mul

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
    Associated ((p : Acris p R) * (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1) - 1))
      (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1) ^ p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy, e⟩ := exists_pow_eq_p_mul η
  have hm := mem_jac (p_dvd_pow _ (theta_mu η))
  rw [map_sub, map_one] at e hm
  generalize algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1) = U at *
  obtain ⟨h, hh⟩ := binom hp (U - 1)
  have hu := Ideal.mem_jacobson_bot.1 (add_mem hy (Ideal.mul_mem_right h _ hm)) 1
  refine ⟨hu.unit, ?_⟩
  have e' : (U - 1) ^ p = (U - 1) * (p * y) := by
    rw [← e, ← pow_succ', Nat.sub_add_cancel hp.pos]
  rw [add_sub_cancel] at hh
  rw [IsUnit.unit_spec, hh, e']
  ring
end CrisAway.Bridge.CrisLoc.CrisAwayLemmas
