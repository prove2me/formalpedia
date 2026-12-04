-- Prove2me | solution 1 for GroundTheory.Global.gaussDual_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:58.653989+00:00
-- url     : https://prove2.me/submissions/51bb6806-e360-42cb-8892-cd83751b50d1

import Mathlib
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_44.hex_35.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDifferential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped Polynomial.Bivariate
universe u
open TrivSqZeroExt
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
namespace GroundTheory.Global
theorem _root_.solution (a : W.toAffine.CoordinateRing) :
    gaussDual K W (algebraMap _ _ a) = gaussDualA K W a :=
  IsLocalization.lift_eq _ _
end GroundTheory.Global
