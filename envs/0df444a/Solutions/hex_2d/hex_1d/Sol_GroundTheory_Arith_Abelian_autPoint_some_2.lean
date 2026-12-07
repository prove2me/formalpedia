-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.autPoint_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:14:30.64408+00:00
-- url     : https://prove2.me/submissions/862fd89c-10e5-4756-9300-55f467543265

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
variable {Fd : Type*} [Field Fd] (V : WeierstrassCurve Fd) (τ : Fd ≃+* Fd)
  (hV : V.map (τ : Fd →+* Fd) = V)
variable [DecidableEq Fd]
theorem solution {x y : Fd} (h : V.toAffine.Nonsingular x y) :
    autPoint V τ hV (.some x y h) = .some (τ x) (τ y) (nonsingular_aut V τ hV h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
