-- Prove2me | solution 1 for GlobalTheory.Katz.pderiv_prod_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:35:24.7011+00:00
-- url     : https://prove2.me/submissions/c8bcf870-62c3-41b0-a913-3e81d671ccf8

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_20.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstMemIntegralDifferentialSubmodule
import Theorems.hex_71.hex_01.Thm_GlobalTheory_Katz_derivation_prod_erase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.Katz
namespace GlobalTheory.Katz
theorem _root_.solution {R τ σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
    (u : σ → MvPowerSeries τ R) (a : σ → ℕ) (j : τ) :
    pderiv R j (∏ s, u s ^ a s) =
      ∑ i, a i • ((∏ s ∈ Finset.univ.erase i, u s ^ a s) * (u i ^ (a i - 1) * pderiv R j (u i))) := by
  rw [derivation_prod_erase]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_pow, nsmul_eq_mul, mul_assoc, mul_left_comm]
end GlobalTheory.Katz
