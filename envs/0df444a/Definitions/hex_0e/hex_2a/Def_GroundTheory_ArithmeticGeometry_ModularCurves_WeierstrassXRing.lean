-- Prove2me | Definitions.hex_0e.hex_2a.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassXRing
-- name    : GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassXRing
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:13:52.462076+00:00
-- url     : https://prove2.me/theorems/0e2a1edc-abb5-553e-a0f0-d68d00f9751c
-- title:
--   Weierstrass XRing
-- statement:
--   Definitions and structural lemmas for Weierstrass XRing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/ModularCurves/WeierstrassXRing.lean

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Theorems.hex_0c.hex_9c.Thm_GroundTheory_Arith_Modular_Weierstrass_monic_infPolynomial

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
noncomputable def xPolynomial : R[X][Y] :=
  Y ^ 3 + C (C W.a₂) * Y ^ 2 + C (C W.a₄ - C W.a₁ * X) * Y + C (C W.a₆ - X ^ 2 - C W.a₃ * X)
theorem degree_xPolynomial_lt : (C (C W.a₂) * Y ^ 2 + C (C W.a₄ - C W.a₁ * X) * Y +
    C (C W.a₆ - X ^ 2 - C W.a₃ * X) : R[X][Y]).degree < 3 := by
  compute_degree!
theorem monic_xPolynomial : (xPolynomial W).Monic := by
  unfold xPolynomial
  rw [add_assoc, add_assoc]
  exact monic_X_pow_add (by simpa [add_assoc] using degree_xPolynomial_lt W)
theorem natDegree_xPolynomial [Nontrivial R] : (xPolynomial W).natDegree = 3 := by
  unfold xPolynomial
  compute_degree!
abbrev XRing : Type u := AdjoinRoot (xPolynomial W)
theorem eval₂_polynomial_XRing :
    (W.toAffine.polynomial).eval₂ (Polynomial.eval₂RingHom (algebraMap R (XRing W))
      (AdjoinRoot.root (xPolynomial W))) (AdjoinRoot.of (xPolynomial W) X) = 0 := by
  have h : AdjoinRoot.mk (xPolynomial W) (Y ^ 3 + C (C W.a₂) * Y ^ 2 + C (C W.a₄ - C W.a₁ * X) * Y +
      C (C W.a₆ - X ^ 2 - C W.a₃ * X)) = 0 := AdjoinRoot.mk_self
  simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_C, coe_eval₂RingHom]
  have ha : ∀ a : R, algebraMap R (XRing W) a = AdjoinRoot.of (xPolynomial W) (C a) := fun a => rfl
  simp only [ha]
  linear_combination -h
theorem eval₂_xPolynomial_coord :
    (xPolynomial W).eval₂ (Polynomial.eval₂RingHom (algebraMap R W.toAffine.CoordinateRing) (yC W))
      (xC W) = 0 := by
  have E := equation_xC_yC W
  simp only [xPolynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    coe_eval₂RingHom]
  linear_combination -E
noncomputable def toXRing : W.toAffine.CoordinateRing →+* XRing W :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap R (XRing W)) (AdjoinRoot.root (xPolynomial W)))
    (AdjoinRoot.of (xPolynomial W) X) (eval₂_polynomial_XRing W)
noncomputable def ofXRing : XRing W →+* W.toAffine.CoordinateRing :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap R W.toAffine.CoordinateRing) (yC W))
    (xC W) (eval₂_xPolynomial_coord W)
theorem infNatDegree [Nontrivial R] : (infPolynomial W).natDegree = 3 := by
  unfold infPolynomial
  compute_degree!
theorem ofXRing_toXRing (a : W.toAffine.CoordinateRing) : ofXRing W (toXRing W a) = a := by
  change ((ofXRing W).comp (toXRing W)) a = RingHom.id _ a
  congr 1
  apply AdjoinRoot.ringHom_ext
  · ext p
    · simp only [toXRing, ofXRing, RingHom.comp_apply, AdjoinRoot.lift_of, coe_eval₂RingHom,
        eval₂_C, RingHom.id_apply]
      change AdjoinRoot.lift _ _ (eval₂_xPolynomial_coord W) (AdjoinRoot.of _ (C p)) = _
      rw [AdjoinRoot.lift_of]
      simp
      rfl
    · simp only [toXRing, ofXRing, RingHom.comp_apply, AdjoinRoot.lift_of, coe_eval₂RingHom,
        eval₂_X, RingHom.id_apply, AdjoinRoot.lift_root]
      rfl
  · simp [toXRing, ofXRing, yC]
theorem toXRing_ofXRing (a : XRing W) : toXRing W (ofXRing W a) = a := by
  change ((toXRing W).comp (ofXRing W)) a = RingHom.id _ a
  congr 1
  apply AdjoinRoot.ringHom_ext
  · ext p
    · simp only [toXRing, ofXRing, RingHom.comp_apply, AdjoinRoot.lift_of, coe_eval₂RingHom,
        eval₂_C, RingHom.id_apply]
      change AdjoinRoot.lift _ _ (eval₂_polynomial_XRing W) (AdjoinRoot.of _ (C p)) = _
      rw [AdjoinRoot.lift_of]
      simp
      rfl
    · simp only [toXRing, ofXRing, RingHom.comp_apply, AdjoinRoot.lift_of, coe_eval₂RingHom,
        eval₂_X, RingHom.id_apply, yC, AdjoinRoot.lift_root]
  · simp only [toXRing, ofXRing, RingHom.comp_apply, AdjoinRoot.lift_root, RingHom.id_apply, xC,
      AdjoinRoot.mk_C, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X]
noncomputable def xRingEquiv : W.toAffine.CoordinateRing ≃+* XRing W :=
  RingEquiv.ofRingHom (toXRing W) (ofXRing W) (RingHom.ext (toXRing_ofXRing W))
    (RingHom.ext (ofXRing_toXRing W))
noncomputable def xAlgEquiv : W.toAffine.CoordinateRing ≃ₐ[R] XRing W :=
  AlgEquiv.ofRingEquiv (f := xRingEquiv W) (fun r => by
    change AdjoinRoot.lift _ _ (eval₂_polynomial_XRing W) (AdjoinRoot.of _ (C r)) = _
    rw [AdjoinRoot.lift_of]
    simp)
section Bases
variable [Nontrivial R]
noncomputable def basisX : Module.Basis (Fin 3) R[X] (XRing W) :=
  (AdjoinRoot.powerBasis' (monic_xPolynomial W)).basis.reindex (finCongr (natDegree_xPolynomial W))
noncomputable def basisI : Module.Basis (Fin 3) R[X] (InfChart W) :=
  (AdjoinRoot.powerBasis' (monic_infPolynomial W)).basis.reindex (finCongr (infNatDegree W))
end Bases
end Weierstrass
end GroundTheory.Arith.Modular


