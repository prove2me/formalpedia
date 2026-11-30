-- Prove2me | solution 1 for GlobalTheory.LinSys.isCoprime_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:34.806692+00:00
-- url     : https://prove2.me/submissions/bf4d7142-7f89-499d-860b-f9f81cfc5ec4

import Mathlib
import Definitions.hex_d7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombinationStatement
import Definitions.hex_f1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSquarefreePolyDistinctZerosOnCurveStatement
import Definitions.hex_58.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLowDegreeCoordsModMulStatement
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDegreeLtTwoCorrectionSimpleZeroStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LinSys
namespace GlobalTheory.LinSys
theorem _root_.solution {A : Type} [CommRing A] {M D : Ideal A} (hM : M.IsMaximal)
    (h : ¬ D ≤ M) : IsCoprime M D := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h'
  exact h (le_sup_right.trans (hM.eq_of_le h' le_sup_left).ge)
end GlobalTheory.LinSys
