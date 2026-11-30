-- Prove2me | solution 1 for CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas.mem_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:31:47.955799+00:00
-- url     : https://prove2.me/submissions/6fb42841-9902-46b2-89e6-945f7c278517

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
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_89.hex_e4.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsExtensionU
import Theorems.hex_f4.hex_77.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_p_dvd_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrisExtensionUnit
universe u
open CrisExtensionUnit.Bridge CrisExtensionUnit.Bridge.CrisLoc CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
open Ideal Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
theorem _root_.solution {y : AcrisZero p R} (hy : y ∈ AcrisZero.pdIdeal p R) :
    algebraMap (AcrisZero p R) (Acris p R) y ∈ jacobson (⊥ : Ideal (Acris p R)) := by
  refine Ideal.isRadical_jacobson _ ⟨p, ?_⟩
  exact IsAdicComplete.le_jacobson_bot (span {(p : Acris p R)})
    (Ideal.mem_span_singleton.2 (p_dvd_pow hy))
end CrisExtensionUnit.Bridge.CrisLoc.CrisExtensionUnitLemmas
