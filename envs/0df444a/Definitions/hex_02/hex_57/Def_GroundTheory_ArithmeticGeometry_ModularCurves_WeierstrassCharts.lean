-- Prove2me | Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
-- name    : GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:06.453824+00:00
-- url     : https://prove2.me/theorems/0257616e-7f06-47c3-a3c4-237e0583457e
-- title:
--   Weierstrass Charts
-- statement:
--   Definitions and structural lemmas for Weierstrass Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassCharts.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
namespace GroundTheory.Arith.Modular
open Polynomial Polynomial.Bivariate
namespace Weierstrass
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
noncomputable def xC : W.toAffine.CoordinateRing := AdjoinRoot.mk W.toAffine.polynomial (C X)
noncomputable def yC : W.toAffine.CoordinateRing := AdjoinRoot.root W.toAffine.polynomial
theorem equation_xC_yC :
    yC W ^ 2 + algebraMap R _ W.a₁ * xC W * yC W + algebraMap R _ W.a₃ * yC W =
      xC W ^ 3 + algebraMap R _ W.a₂ * xC W ^ 2 + algebraMap R _ W.a₄ * xC W +
        algebraMap R _ W.a₆ := by
  have h : AdjoinRoot.mk W.toAffine.polynomial (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
  have ha : ∀ a : R, algebraMap R W.toAffine.CoordinateRing a =
      AdjoinRoot.mk W.toAffine.polynomial (C (C a)) := fun a => rfl
  simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X] at h
  simp only [xC, yC, ha]
  linear_combination h
noncomputable def infPolynomial : R[X][Y] :=
  Y ^ 3 + C (C W.a₂ * X) * Y ^ 2 + C (C W.a₄ * X ^ 2 - C W.a₁ * X) * Y +
    C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X)
abbrev InfChart : Type u := AdjoinRoot (infPolynomial W)
noncomputable def xI : InfChart W := AdjoinRoot.root (infPolynomial W)
noncomputable def zI : InfChart W := AdjoinRoot.of (infPolynomial W) X
abbrev Overlap : Type u := Localization.Away (yC W)
noncomputable def yInv : Overlap W := IsLocalization.Away.invSelf (yC W)
theorem yC_mul_yInv : algebraMap _ (Overlap W) (yC W) * yInv W = 1 :=
  IsLocalization.Away.mul_invSelf (yC W)
theorem eval₂_infPolynomial :
    (infPolynomial W).eval₂ (Polynomial.eval₂RingHom (algebraMap R (Overlap W)) (yInv W))
      (algebraMap _ (Overlap W) (xC W) * yInv W) = 0 := by
  have E := congrArg (algebraMap W.toAffine.CoordinateRing (Overlap W)) (equation_xC_yC W)
  have H := yC_mul_yInv W
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at E
  simp only [infPolynomial, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sub,
    Polynomial.coe_eval₂RingHom]
  set u := yInv W
  set x := algebraMap _ (Overlap W) (xC W)
  set y := algebraMap _ (Overlap W) (yC W)
  linear_combination (-u ^ 3) * E +
    (algebraMap R (Overlap W) W.a₁ * x * u ^ 2 + algebraMap R (Overlap W) W.a₃ * u ^ 2 +
      u * (y * u + 1)) * H
noncomputable def infToOverlap : InfChart W →ₐ[R] Overlap W where
  toRingHom := AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap R (Overlap W)) (yInv W))
    (algebraMap _ (Overlap W) (xC W) * yInv W) (eval₂_infPolynomial W)
  commutes' a := by
    change AdjoinRoot.lift _ _ (eval₂_infPolynomial W) (AdjoinRoot.of _ (C a)) = _
    rw [AdjoinRoot.lift_of]
    simp
end Weierstrass
end GroundTheory.Arith.Modular


