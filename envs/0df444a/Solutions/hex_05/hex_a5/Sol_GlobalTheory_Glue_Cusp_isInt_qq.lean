-- Prove2me | solution 1 for GlobalTheory.Glue.Cusp.isInt_qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:15.245563+00:00
-- url     : https://prove2.me/submissions/17545bf8-b7e7-4917-8ae8-22ebbb4a48f9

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
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow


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
theorem _root_.solution (T : K5.Tower p Ωl) (n : ℕ) : IsIntegral (O0 p) (T.qq n) := by
  refine IsIntegral.of_pow (pow_pos hp.out.pos n) ?_
  rw [Basic.qq_pow]
  exact isIntegral_algebraMap
end GlobalTheory.Glue.Cusp
