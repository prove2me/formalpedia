-- Prove2me | solution 1 for GlobalTheory.LKDef.trace_definite_forms_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:39:44.489071+00:00
-- url     : https://prove2.me/submissions/46dec480-8076-4d4c-8348-63b38c75ab7c

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceDefiniteFormEqSumConjClassesStatement
import Definitions.hex_c6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentSumEqZeroOfOrbitalIntegralEqZeroStatement
import Definitions.hex_cf.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiInvariantTestFunctionSum
import Definitions.hex_38.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieModelBaseChangeMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_0e.hex_2a.Thm_GlobalTheory_T_bi_invariant_test_function_sum
import Theorems.hex_80.hex_c3.Thm_GlobalTheory_T_centSum_eq_zero_of_orbitalIntegral_eq_zero
import Theorems.hex_1b.hex_43.Thm_GlobalTheory_T_heckeTrace_definiteForm_eq_sum_conjClasses
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
namespace GlobalTheory.LKDef
theorem _root_.solution : TraceDefinitePairsEqAutomorphicTrace := by
  intro p _ G ha V _ _ _ ξ wt hξ L f hf hfb K' f' hf' hf'b hvan
  rw [GlobalTheory.T.bi_invariant_test_function_sum p G ha wt L f hf hfb K' f' hf' hf'b]
  unfold dTrace
  refine finsum_congr (fun q => ?_)
  rw [GlobalTheory.T.heckeTrace_definiteForm_eq_sum_conjClasses p G ha V ξ L f hf hfb K' f' hf' hf'b (Quot.out q)]
  refine finsum_congr (fun c => ?_)
  split_ifs with h
  · rw [hξ (Quot.out q) (Quotient.out c) h.1 h.2.1]
  · rw [GlobalTheory.T.centSum_eq_zero_of_orbitalIntegral_eq_zero p G ha L f hf hfb K' f' hf' hf'b (Quot.out q) (Quotient.out c)
      (hvan (Quot.out q) _ _ _ (Quotient.out c) h), mul_zero]
end GlobalTheory.LKDef
