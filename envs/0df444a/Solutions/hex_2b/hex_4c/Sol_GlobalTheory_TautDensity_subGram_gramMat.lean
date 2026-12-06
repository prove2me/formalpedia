-- Prove2me | solution 1 for GlobalTheory.TautDensity.subGram_gramMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:30.664184+00:00
-- url     : https://prove2.me/submissions/5ef8d273-0c50-4ca3-bf0d-fbf4bbfc9e34

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue
import Theorems.hex_99.hex_4e.Thm_GlobalTheory_TautDensity_ofReal_u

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
theorem _root_.solution (z : ReciprocityTheory.L2DbarEstimates.V 1) :
    subGram (gramMat z) = of fun _ _ => ((ArithHeightModel.u z : ℝ) : ℂ) := by
  rw [ofReal_u]; rfl
end GlobalTheory.TautDensity
