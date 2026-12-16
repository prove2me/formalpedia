-- Prove2me | Definitions.hex_d9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:24:26.092041+00:00
-- url     : https://prove2.me/theorems/d91b6770-636c-5f96-acbd-1a2b0c8b8d13
-- title:
--   Top Degree Form Coeff Prod Det Hermitian Square Pow Nonne
-- statement:
--   Definitions and structural lemmas for Top Degree Form Coeff Prod Det Hermitian Square Pow Nonne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdDetHermitianSquarePowNonne.lean

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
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
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
namespace GlobalTheory.PointFormSign.TopPos
open GlobalTheory.GoodMetric.LinSubst
variable {n : ℕ}
def pairForm (u v : Fin n → ℂ) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ p : Fin n × Fin n, C (u p.1 * starRingEnd ℂ (v p.2)) * X p
end GlobalTheory.PointFormSign.TopPos


