-- Prove2me | Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraMulOfProdEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraMulOfProdEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:39:55.230238+00:00
-- url     : https://prove2.me/theorems/1ed6f14b-c4dc-536e-a1dc-d1e225db2284
-- title:
--   Taylor Polynomial Eval Algebra Mul Of Prod Eq Zero
-- statement:
--   Definitions and structural lemmas for Taylor Polynomial Eval Algebra Mul Of Prod Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPolynomialEvalAlgebraMulOfProdEqZero.lean

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWordEqCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
namespace GlobalTheory.PeriodFamily
section
variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D]
variable [Algebra ℂ D]
end
end GlobalTheory.PeriodFamily


