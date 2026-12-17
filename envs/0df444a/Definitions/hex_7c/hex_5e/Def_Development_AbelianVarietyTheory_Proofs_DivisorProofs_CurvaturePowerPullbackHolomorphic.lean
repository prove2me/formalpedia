-- Prove2me | Definitions.hex_7c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePowerPullbackHolomorphic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:08:03.80379+00:00
-- url     : https://prove2.me/theorems/7c5eff42-67f3-5579-89d1-369be655c4c6
-- title:
--   Curvature Power Pullback Holomorphic
-- statement:
--   Definitions and structural lemmas for Curvature Power Pullback Holomorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurvaturePowerPullbackHolomorphic.lean

import Mathlib
import Definitions.hex_ba.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAevalSym
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvPolyPullback
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
set_option autoImplicit false
namespace GlobalTheory.ChernCalc.HoloPull
noncomputable def subst {n n' : ℕ} (L : V n' →L[ℂ] V n) :
    MvPolynomial (Fin n × Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n' × Fin n') ℂ :=
  aeval fun x : Fin n × Fin n => ∑ c, ∑ d, C (L (coordVec c) x.1 * (starRingEnd ℂ) (L (coordVec d) x.2)) *
    (X (c, d) : MvPolynomial (Fin n' × Fin n') ℂ)
variable {n n' : ℕ} {r : Type} [Fintype r] [DecidableEq r] {G : V n → Matrix r r ℂ} {φ : V n' → V n} {w : V n'}
end GlobalTheory.ChernCalc.HoloPull
namespace GlobalTheory.ChernCalc
end GlobalTheory.ChernCalc


