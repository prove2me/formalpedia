-- Prove2me | solution 1 for GlobalTheory.TautDensity.contDiffAt_frameMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:12:48.80517+00:00
-- url     : https://prove2.me/submissions/af09742e-c99d-4d04-a55d-7da4a5b8a382

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TautDensity
namespace GlobalTheory.TautDensity
theorem _root_.solution (z : ReciprocityTheory.L2DbarEstimates.V 1) (a b : Fin 1 ⊕ Fin 1) :
    ContDiffAt ℂ 1 (fun w => frameMat w a b) z := by
  rcases a with a | a <;> rcases b with b | b
  exacts [contDiffAt_const, contDiffAt_const,
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1) : ReciprocityTheory.L2DbarEstimates.V 1 →L[ℂ] ℂ).contDiff.contDiffAt,
    contDiffAt_const]
end GlobalTheory.TautDensity
