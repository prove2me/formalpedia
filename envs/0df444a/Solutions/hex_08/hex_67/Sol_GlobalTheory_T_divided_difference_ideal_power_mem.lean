-- Prove2me | solution 1 for GlobalTheory.T.divided_difference_ideal_power_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:21:17.375404+00:00
-- url     : https://prove2.me/submissions/3733889c-43bd-4a22-bf8f-6dfaacf38a3f

import Mathlib
import Definitions.hex_11.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMem
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Definitions.hex_05.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMemStatement
import Theorems.hex_b2.hex_f4.Thm_GlobalTheory_FilCoeff_d_mul_x_one_mem_span_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B], (∀ n : ℕ, n ≠ 0 → IsUnit (n : B)) → ∀ (d q u : B), IsUnit u → q - 1 = d * u → ∀ (s : ℕ) (x : ℕ → B), (∀ k : ℕ, ∑ i ∈ Finset.range s, (q ^ k - 1) ^ i * Ring.inverse (i.factorial : B) * x i ∈ Ideal.span {d ^ s}) → d * x 1 ∈ Ideal.span {d ^ s} := by
  first | exact @GlobalTheory.FilCoeff.d_mul_x_one_mem_span_pow | exact GlobalTheory.FilCoeff.d_mul_x_one_mem_span_pow | (intros; apply GlobalTheory.FilCoeff.d_mul_x_one_mem_span_pow <;> assumption)
end _root_.GlobalTheory.T
