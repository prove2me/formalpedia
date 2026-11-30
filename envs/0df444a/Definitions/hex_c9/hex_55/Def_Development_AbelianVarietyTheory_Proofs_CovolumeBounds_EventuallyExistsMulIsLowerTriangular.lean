-- Prove2me | Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T19:51:24.765086+00:00
-- url     : https://prove2.me/theorems/c955daa9-49e6-4aa7-bdbd-9da89ea2d46e
-- title:
--   Eventually Exists Mul Is Lower Triangular
-- statement:
--   Definitions and structural lemmas for Eventually Exists Mul Is Lower Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/EventuallyExistsMulIsLowerTriangular.lean

import Mathlib
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Topology Filter
open GlobalTheory.MvPoly
namespace GlobalTheory.Harm
section Adjoint
variable {σ τ : Type*} [Fintype σ] [Fintype τ]
variable {T κ : Type*} [Fintype T] [Fintype κ] {p q : ℕ}
end Adjoint
section Triangular
variable {R : Type*} [CommRing R] {T : Type*} [Fintype T] {p q n : ℕ}
end Triangular
section Density
variable {T κ : Type*} [Fintype κ] {p q n : ℕ}
end Density
end GlobalTheory.Harm


