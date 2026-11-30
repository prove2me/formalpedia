-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.PrimeDivisor.heightOneSpectrum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:36:27.628941+00:00
-- url     : https://prove2.me/submissions/017e49d2-e6a6-43d3-80c5-88762912a412

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
omit [IsLocallyNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh.PrimeDivisor
theorem _root_.solution (x : PrimeDivisor X)
    (w : HeightOneSpectrum (X.presheaf.stalk x.point)) : w = x.heightOneSpectrum := by
  have := x.dimensionLEOne_stalk
  have hmax : w.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
  ext1
  exact IsLocalRing.eq_maximalIdeal hmax
end GroundTheory.Arith.SchemeCoh.PrimeDivisor
