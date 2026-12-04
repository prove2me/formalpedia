-- Prove2me | Definitions.hex_44.hex_35.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDifferential
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_ReductionDifferential
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:11:01.773362+00:00
-- url     : https://prove2.me/theorems/4435636b-e758-5955-b408-c0db3f6d7d7d
-- title:
--   Reduction Differential
-- statement:
--   Definitions and structural lemmas for Reduction Differential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean

import Mathlib
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_9a.hex_cf.Thm_GroundTheory_Global_algebraMap_gaussX
import Theorems.hex_bb.hex_3b.Thm_GroundTheory_Global_algebraMap_gaussY
import Theorems.hex_3b.hex_9f.Thm_GroundTheory_Global_coordinateRing_ringHom_ext
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom


set_option autoImplicit false
namespace GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped Polynomial.Bivariate
universe u
section Delta
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
def invDeriv (f : E.toAffine.FunctionField) : E.toAffine.FunctionField :=
  invCoeff E (D F E.toAffine.FunctionField f)
theorem invCoeff_smul_mul (c : E.toAffine.FunctionField) (η : KaehlerDifferential F E.toAffine.FunctionField) :
    invCoeff E (c • η) = c * invCoeff E η :=
  invCoeff_eq E (by rw [mul_smul, invCoeff_smul])
theorem invDeriv_add (f g : E.toAffine.FunctionField) :
    invDeriv E (f + g) = invDeriv E f + invDeriv E g := by
  rw [invDeriv, map_add, invCoeff_add]; rfl
theorem invDeriv_mul (f g : E.toAffine.FunctionField) :
    invDeriv E (f * g) = f * invDeriv E g + g * invDeriv E f := by
  rw [invDeriv, Derivation.leibniz, invCoeff_add, invCoeff_smul_mul, invCoeff_smul_mul]; rfl
theorem invDeriv_algebraMap (c : F) : invDeriv E (algebraMap F _ c) = 0 := by
  rw [invDeriv, D_coeff, invCoeff_zero]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
end Delta
section Dual
open TrivSqZeroExt
def dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    TrivSqZeroExt R R →+* TrivSqZeroExt S S where
  toFun z := inl (f z.fst) + inr (f z.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [fst_mul, snd_mul, MulOpposite.smul_eq_mul_unop]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
def invDerivHom : E.toAffine.FunctionField →+*
    TrivSqZeroExt E.toAffine.FunctionField E.toAffine.FunctionField where
  toFun f := inl f + inr (invDeriv E f)
  map_one' := by
    have h1 : invDeriv E 1 = 0 := by
      rw [← map_one (algebraMap F E.toAffine.FunctionField), invDeriv_algebraMap]
    ext <;> simp [h1]
  map_mul' a b := by
    ext <;> simp [fst_mul, snd_mul, MulOpposite.smul_eq_mul_unop, invDeriv_mul]
    ring
  map_zero' := by
    have h0 : invDeriv E 0 = 0 := by
      simpa using invDeriv_algebraMap E 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [invDeriv_add]
end Dual
section Gauss
open TrivSqZeroExt
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪)
def gaussDX : gaussRing W :=
  2 * gaussY W + algebraMap 𝒪 _ W.a₁ * gaussX W + algebraMap 𝒪 _ W.a₃
def gaussDY : gaussRing W :=
  3 * gaussX W ^ 2 + 2 * algebraMap 𝒪 _ W.a₂ * gaussX W + algebraMap 𝒪 _ W.a₄ -
    algebraMap 𝒪 _ W.a₁ * gaussY W
theorem gauss_equation (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] :
    (W.map (algebraMap 𝒪 (gaussRing W))).toAffine.Equation (gaussX W) (gaussY W) := by
  have h := equation_gen (W.baseChange K)
  rw [← algebraMap_gaussX W K, ← algebraMap_gaussY W K] at h
  have e : (W.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField =
      (W.map (algebraMap 𝒪 (gaussRing W))).map (algebraMap (gaussRing W) _) :=
    (gaussCurve_map_functionField K W W).symm
  rw [e] at h
  exact (WeierstrassCurve.Affine.map_equation (W.map (algebraMap 𝒪 (gaussRing W))).toAffine
    (IsFractionRing.injective _ (W.baseChange K).toAffine.FunctionField) _ _).mp h
theorem gauss_dual_equation (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] :
    (W.map ((inlHom (gaussRing W) (gaussRing W)).comp (algebraMap 𝒪 (gaussRing W)))).toAffine.Equation
      (inl (gaussX W) + inr (gaussDX W)) (inl (gaussY W) + inr (gaussDY W)) := by
  have e := (WeierstrassCurve.Affine.equation_iff _ _).1 (gauss_equation W K)
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at e
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, RingHom.comp_apply, inlHom_apply]
  ext
  · simp only [fst_add, fst_mul, fst_pow, fst_inl, fst_inr, add_zero]
    linear_combination e
  · simp only [fst_add, fst_mul, fst_pow, fst_inl, fst_inr, snd_add, snd_mul, snd_pow, snd_inl,
      snd_inr, add_zero, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.pred_eq_sub_one, mul_zero, zero_mul]
    simp only [gaussDX, gaussDY]
    norm_num
    ring
end Gauss
section GaussDeriv
open TrivSqZeroExt
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
def gaussDualA : W.toAffine.CoordinateRing →+* TrivSqZeroExt (gaussRing W) (gaussRing W) :=
  AdjoinRoot.lift (eval₂RingHom ((inlHom (gaussRing W) (gaussRing W)).comp
      (algebraMap 𝒪 (gaussRing W))) (inl (gaussX W) + inr (gaussDX W)))
    (inl (gaussY W) + inr (gaussDY W))
    (eval₂_polynomial_of_equation W _ (gauss_dual_equation W K))
theorem gaussDualA_algebraMap (c : 𝒪) :
    gaussDualA K W (algebraMap 𝒪 _ c) = inl (algebraMap 𝒪 (gaussRing W) c) := by
  rw [IsScalarTower.algebraMap_apply 𝒪 𝒪[X] W.toAffine.CoordinateRing, AdjoinRoot.algebraMap_eq,
    gaussDualA, AdjoinRoot.lift_of]
  simp
theorem gaussDualA_X :
    gaussDualA K W (CoordinateRing.mk W (C X)) = inl (gaussX W) + inr (gaussDX W) := by
  rw [AdjoinRoot.mk_C, gaussDualA, AdjoinRoot.lift_of]
  simp
theorem gaussDualA_Y :
    gaussDualA K W (CoordinateRing.mk W Y) = inl (gaussY W) + inr (gaussDY W) := by
  rw [AdjoinRoot.mk_X, gaussDualA, AdjoinRoot.lift_root]
theorem fst_gaussDualA (a : W.toAffine.CoordinateRing) :
    (gaussDualA K W a).fst = algebraMap _ (gaussRing W) a := by
  have : ((fstHom 𝒪 (gaussRing W) (gaussRing W)).toRingHom).comp (gaussDualA K W) =
      algebraMap _ (gaussRing W) := by
    apply coordinateRing_ringHom_ext
    · intro c
      simp [gaussDualA_algebraMap, ← IsScalarTower.algebraMap_apply]
    · show (gaussDualA K W (CoordinateRing.mk W (C X))).fst = _
      rw [gaussDualA_X, fst_add, fst_inl, fst_inr, add_zero]; rfl
    · show (gaussDualA K W (CoordinateRing.mk W Y)).fst = _
      rw [gaussDualA_Y, fst_add, fst_inl, fst_inr, add_zero]; rfl
  exact congrArg (fun f => f a) this
def gaussDual : gaussRing W →+* TrivSqZeroExt (gaussRing W) (gaussRing W) :=
  IsLocalization.lift (M := (gaussPrime W).primeCompl) (S := gaussRing W) (g := gaussDualA K W)
    fun s => isUnit_iff_isUnit_fst.2 (by
      rw [fst_gaussDualA]; exact IsLocalization.map_units (gaussRing W) s)
def gaussDeriv (g : gaussRing W) : gaussRing W := (gaussDual K W g).snd
end GaussDeriv
section Compat
open TrivSqZeroExt
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [W.IsElliptic]
end Compat
section Isog
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
  [W.IsElliptic] [W'.IsElliptic] (φ : Isogeny (W.baseChange K) (W'.baseChange K))
end Isog
end
end GroundTheory.Global


