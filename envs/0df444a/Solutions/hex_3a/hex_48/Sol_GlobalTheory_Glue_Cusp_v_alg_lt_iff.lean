-- Prove2me | solution 1 for GlobalTheory.Glue.Cusp.v_alg_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:27.46329+00:00
-- url     : https://prove2.me/submissions/73a3aa84-2c04-4e68-996a-712d275f1555

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_08.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletedLaurentQuotPrimeEquivLaurentFp
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqExpOfRat
import Definitions.hex_01.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicElementApproximation
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismOnExtensionPointwiseStatement
import Definitions.hex_0d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphismExtensionUniformStatement
import Definitions.hex_54.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerBasisIndependentStatement
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerReductionCongruenceStatement
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesAlgebraicConstantStatement
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueAlgebraicPolynomialDivisibleStatement
import Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspInhabited
import Theorems.hex_41.hex_c6.Thm_GlobalTheory_Glue_Cusp_v_alg_le
import Theorems.hex_9d.hex_58.Thm_GlobalTheory_K5_completed_laurent_isDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.Cusp
open GlobalTheory.K5 GlobalTheory.KZ Polynomial
open scoped NNReal
variable {p : ℕ} [hp : Fact p.Prime] {Ωl : Type} [Field Ωl] [Algebra (O0 p) Ωl]
  {v : Valuation Ωl ℝ≥0}
namespace GlobalTheory.Glue.Cusp
theorem _root_.solution (hv : ∀ x : Ωl, v x ≤ 1 ↔ IsInt p x) (h1 : v (p : Ωl) < 1) (b : O0 p) :
    v (algebraMap (O0 p) Ωl b) < 1 ↔ (p : O0 p) ∣ b := by
  obtain ⟨_, hd, hirr⟩ := completed_laurent_isDVR p
  constructor
  · intro hb
    rw [← Ideal.mem_span_singleton, ← hirr.maximalIdeal_eq]
    intro hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have h2 : v (algebraMap (O0 p) Ωl b) * v (algebraMap (O0 p) Ωl c) = 1 := by
      rw [← map_mul, ← map_mul, hc, map_one, map_one]
    exact absurd h2 (mul_lt_one_of_nonneg_of_lt_one_left zero_le hb (v_alg_le hv c)).ne
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_mul, map_natCast]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 (v_alg_le hv c)
end GlobalTheory.Glue.Cusp
