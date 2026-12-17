-- Prove2me | Definitions.hex_a1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffCompHolomorphicJacobianSq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffCompHolomorphicJacobianSq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:14.729478+00:00
-- url     : https://prove2.me/theorems/a18515c6-2724-53c4-a497-c95c99328553
-- title:
--   Transgression Top Coeff Comp Holomorphic Jacobian Sq
-- statement:
--   Definitions and structural lemmas for Transgression Top Coeff Comp Holomorphic Jacobian Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransgressionTopCoeffCompHolomorphicJacobianSq.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffLinearSubstitutionStatement
import Definitions.hex_d0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtingerDerivsCompHolomorphicPullbackDz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.ChartGlue GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix ComplexConjugate
namespace GlobalTheory.GoodTop.CorrHolo
variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r]
def coordMat (L : V n →L[ℂ] V n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun c a => L (coordVec a) c
variable {φ : V n → V n} {w : V n}
end GlobalTheory.GoodTop.CorrHolo
namespace GlobalTheory.GoodTop
open CorrHolo
end GlobalTheory.GoodTop


