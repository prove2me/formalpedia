-- Prove2me | solution 3 for GroundTheory.Global.reduceHom_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:12.917608+00:00
-- url     : https://prove2.me/submissions/a4ecc449-806d-48e8-9d5e-1b110c46e7bb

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold reduceHom; try unfold reduceFF; first | rfl | simp_all | ring | omega | grind | aesop)
