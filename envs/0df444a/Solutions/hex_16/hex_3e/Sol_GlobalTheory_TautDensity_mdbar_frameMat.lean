-- Prove2me | solution 1 for GlobalTheory.TautDensity.mdbar_frameMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:16:19.224101+00:00
-- url     : https://prove2.me/submissions/4159145d-759d-4b78-9701-bf56d1aa38f9

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue
import Theorems.hex_38.hex_a2.Thm_GlobalTheory_TautDensity_contDiffAt_frameMat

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
theorem _root_.solution (z η : ReciprocityTheory.L2DbarEstimates.V 1) : mdbar frameMat z η = 0 := by
  ext a b
  rw [mdbar_apply, dbar_eq_zero ((contDiffAt_frameMat z a b).differentiableAt one_ne_zero)]
  rfl
end GlobalTheory.TautDensity
