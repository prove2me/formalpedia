-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_proof_ec039cb7cb80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:12:41.653283+00:00
-- url     : https://prove2.me/submissions/cf7b84ca-21b8-48e9-9d57-67b3ca679ece

import Mathlib
import Definitions.hex_24.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Statements
import Definitions.hex_e6.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsSchur
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_JacobiTrudi
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PSchCompleteGenerating
import Theorems.hex_23.hex_42.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_coeff_prod_geomSeries_eval_8ca3da264bb5
import Theorems.hex_ff.hex_68.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_coe_prod_one_sub_46d3c6e30d7b
import Theorems.hex_05.hex_be.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SchCompleteGenerating_prod_one_sub_mul_prod_geomSeries_30fe39ac5687

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open MvPolynomial Finset
noncomputable section
open GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating
namespace GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating
theorem _root_.solution : Statement := by
  intro N y d
  have key := congrArg (PowerSeries.coeff d) (prod_one_sub_mul_prod_geomSeries y)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (∏ i : Fin N, (1 - PowerSeries.C (y i) * PowerSeries.X)) *
      PowerSeries.coeff b (∏ i : Fin N, Schur.geomSeries (y i))), PowerSeries.coeff_one] at key
  simp only [coeff_prod_geomSeries_eval, ← coe_prod_one_sub, Polynomial.coeff_coe] at key
  exact key
end GroundTheory.Heights₂.Heights.RestTerms.SchCompleteGenerating
