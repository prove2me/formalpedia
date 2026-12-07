-- Prove2me | solution 2 for GroundTheory.Global.reduceHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:23:45.906246+00:00
-- url     : https://prove2.me/submissions/1cb79bb6-423c-460f-98db-ab873524396b

import Mathlib
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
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
  [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]
variable (W' : WeierstrassCurve 𝒪) [W'.IsElliptic]
theorem solution (Q : isogHom (W.baseChange K) (W'.baseChange K)) :
    (reduceHom K W W' Q).1 = reduceFF K W W' Q.1 := by 
  rfl
