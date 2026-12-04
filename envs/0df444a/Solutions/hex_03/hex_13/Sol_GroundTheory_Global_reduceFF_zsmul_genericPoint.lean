-- Prove2me | solution 1 for GroundTheory.Global.reduceFF_zsmul_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:15:43.903642+00:00
-- url     : https://prove2.me/submissions/173fcd16-ce45-4249-b8b1-a6af79e8ec8f

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Theorems.hex_f9.hex_44.Thm_GroundTheory_Global_reduceFF_genericPoint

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
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (n : ℤ) :
    reduceFF K W W (n • GroundTheory.Arith.Abelian.genericPoint (W.baseChange K)) =
      n • GroundTheory.Arith.Abelian.genericPoint (W.map (residue 𝒪)) := by
  rw [map_zsmul, reduceFF_genericPoint]
end GroundTheory.Global
