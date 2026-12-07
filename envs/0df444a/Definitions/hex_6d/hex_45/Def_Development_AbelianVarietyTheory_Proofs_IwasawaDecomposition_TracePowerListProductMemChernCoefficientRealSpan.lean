-- Prove2me | Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerListProductMemChernCoefficientRealSpan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerListProductMemChernCoefficientRealSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:50:20.111382+00:00
-- url     : https://prove2.me/theorems/6d45f615-2567-5208-a67d-e11f901ec9d8
-- title:
--   Trace Power List Product Mem Chern Coefficient Real Span
-- statement:
--   Definitions and structural lemmas for Trace Power List Product Mem Chern Coefficient Real Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerListProductMemChernCoefficientRealSpan.lean

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevNegFinSumBlockDiagonalMatrixStatement
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSumStatement
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieTensorProductStatement
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEqSumSmulCoeffCharpolyRevPowStatement
import Definitions.hex_f6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolyRepCombinationPurePowerTraceStatement
import Definitions.hex_f4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowFinProdKroneckerAddBinomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
namespace GlobalTheory.GoodMetric.ChernSpan
variable {ι : Type} [Fintype ι] {m : ι → ℕ}
end GlobalTheory.GoodMetric.ChernSpan


