-- Prove2me | Definitions.hex_5e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionMetricSegmentPolynomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionMetricSegmentPolynomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:27:14.746828+00:00
-- url     : https://prove2.me/theorems/5e2f1c51-5ad2-51f3-8741-48b71bbdd7c0
-- title:
--   Self Intersection Metric Segment Polynomial
-- statement:
--   Definitions and structural lemmas for Self Intersection Metric Segment Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionMetricSegmentPolynomial.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionContinuousLimit
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormPowerIntegralHermLineBundlePowStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e2.hex_cf.Thm_GlobalTheory_HasTriangularWeight_poly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSAmp.SelfPoly
open MvPolynomial
def poly (Θ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (D : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (D + 2),
    Polynomial.C ((D + 1).choose i * Θ (X 0 ^ i * X 1 ^ (D + 1 - i))) * Polynomial.X ^ i
end GlobalTheory.HSAmp.SelfPoly
namespace GlobalTheory.HSAmp.SelfPoly
open MvPolynomial HermLB
end GlobalTheory.HSAmp.SelfPoly


