-- Prove2me | solution 1 for GlobalTheory.KZ.AutoPin.norm_eval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:52:42.982299+00:00
-- url     : https://prove2.me/submissions/32bc7acb-e168-42a7-952f-3337cd5dc022

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution {l : ℕ} [Fact l.Prime] (p : Polynomial (Qbar l)) (N : ℕ) (x : Qbar l) (hx : ‖x‖ ≤ 1)
    (hp : ∀ n, ‖p.coeff n‖ ≤ 1) (h0 : ∀ n < N, p.coeff n = 0) : ‖p.eval x‖ ≤ ‖x‖ ^ N := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
  by_cases h : n < N
  · rw [h0 n h, zero_mul, norm_zero]; positivity
  · rw [norm_mul, norm_pow]
    exact le_trans (mul_le_of_le_one_left (by positivity) (hp n))
      (pow_le_pow_of_le_one (norm_nonneg _) hx (not_lt.1 h))
end GlobalTheory.KZ.AutoPin
