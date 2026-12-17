-- Prove2me | Definitions.hex_10.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTransgressionFormHolomorphicPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTransgressionFormHolomorphicPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:04.80759+00:00
-- url     : https://prove2.me/theorems/10b3c98c-9721-5d61-a704-af0c1992a012
-- title:
--   Chern Transgression Form Holomorphic Pullback
-- statement:
--   Definitions and structural lemmas for Chern Transgression Form Holomorphic Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTransgressionFormHolomorphicPullback.lean

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_a0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphicStatement
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_5c.hex_f4.Thm_GlobalTheory_HermFrame_conn_add_vec
import Theorems.hex_e3.hex_b6.Thm_GlobalTheory_HermFrame_conn_smul_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
noncomputable section
namespace GlobalTheory.ChernCalc
def connectionMatrixDifferenceLinearMap {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (G G' : V n → Matrix r r ℂ) (v : V n) :
    V n →ₗ[ℂ] Matrix r r ℂ where
  toFun ξ := conn G v ξ - conn G' v ξ
  map_add' ξ ξ' := by rw [conn_add_vec, conn_add_vec]; abel
  map_smul' c ξ := by rw [conn_smul_vec, conn_smul_vec, smul_sub]; rfl
end GlobalTheory.ChernCalc
end


