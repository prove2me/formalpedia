-- Prove2me | solution 2 for GlobalTheory.HatNF.basicLiftAll_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:18:46.355294+00:00
-- url     : https://prove2.me/submissions/5f4a3b76-a932-4185-8e27-9cc2c6ee21df

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_8f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperatorStatement
import Definitions.hex_e2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLifStatement
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftConjLastMinorMulRadialPairTermStatement
import Definitions.hex_82.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombinationStatement
import Definitions.hex_7d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BasicOperatorsPolynomialLiftNoInversePower
import Theorems.hex_9f.hex_65.Thm_GlobalTheory_HatNF_mem_nfSpan_zero_zero_one_of_mem
import Theorems.hex_c1.hex_60.Thm_GlobalTheory_T_exists_polyDiffOp_radialPart_eq_shiftedOperator
import Theorems.hex_f6.hex_90.Thm_GlobalTheory_T_mirrorTodaRadialOperator_polynomialCoefficient_lift
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_T_polyLift_conjLastMinor_mul_radialPairTerm
import Theorems.hex_28.hex_05.Thm_GlobalTheory_T_polynomial_lift_dual_operator_combination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
namespace GlobalTheory.HatNF
theorem _root_.solution : BasicLiftAll (fun _ => 0) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d hD hN x hx
  obtain ⟨y, -, h | h | h | h⟩ := hx
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.exists_polyDiffOp_radialPart_eq_shiftedOperator Wp Wq P Bs X μ L st l0 d hD hN y)
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.mirrorTodaRadialOperator_polynomialCoefficient_lift Wp Wq P Bs X μ L st l0 d hD hN y)
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.polyLift_conjLastMinor_mul_radialPairTerm Wp Wq P Bs X μ L st l0 d hD hN y)
  · exact mem_nfSpan_zero_zero_one_of_mem d _ (h ▸ GlobalTheory.T.polynomial_lift_dual_operator_combination Wp Wq P Bs X μ L st l0 d hD hN y)
end GlobalTheory.HatNF
