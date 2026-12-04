-- Prove2me | Definitions.hex_c1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeG
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeG
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:12:10.170765+00:00
-- url     : https://prove2.me/theorems/c12944cf-2490-5dfc-95e6-7a1defceec72
-- title:
--   Is Neg Hermitian Square Curvature Bounded Domain Hodge G
-- statement:
--   Definitions and structural lemmas for Is Neg Hermitian Square Curvature Bounded Domain Hodge G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureBoundedDomainHodgeG.lean

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PointFormSign.DomCurv
section Sqrt
open scoped MatrixOrder
end Sqrt
variable {m r : ℕ}
def domForm (m r : ℕ) (x : Fin m → Fin r → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  1 - Matrix.of x * (Matrix.of x)ᴴ
end GlobalTheory.PointFormSign.DomCurv
namespace GlobalTheory.PointFormSign
end GlobalTheory.PointFormSign


