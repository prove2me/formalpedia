-- Prove2me | Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:00:39.959245+00:00
-- url     : https://prove2.me/theorems/41bab2f5-193c-5fac-a06c-78550030b3ac
-- title:
--   Weil Galois Function Field
-- statement:
--   Definitions and structural lemmas for Weil Galois Function Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
section Coord
theorem polynomial_map_galois (σ : L ≃ₐ[K] L) :
    (W₀.baseChange L).toAffine.polynomial.map (mapRingHom (σ : L →+* L)) =
      (W₀.baseChange L).toAffine.polynomial := by
  have h1 : (W₀.baseChange L).map (σ : L →+* L) = W₀.baseChange L :=
    WeierstrassCurve.map_baseChange (R := K) (S := K) W₀ (σ : L →ₐ[K] L)
  rw [← Affine.map_polynomial]
  exact congrArg (fun V : WeierstrassCurve L => V.toAffine.polynomial) h1
noncomputable def galCoord (σ : L ≃ₐ[K] L) :
    (W₀.baseChange L).toAffine.CoordinateRing ≃+* (W₀.baseChange L).toAffine.CoordinateRing :=
  Ideal.quotientEquiv _ _ (Polynomial.mapEquiv (Polynomial.mapEquiv σ.toRingEquiv)) (by
    have h : (Polynomial.mapEquiv (Polynomial.mapEquiv σ.toRingEquiv))
        (W₀.baseChange L).toAffine.polynomial = (W₀.baseChange L).toAffine.polynomial :=
      polynomial_map_galois W₀ σ
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun q => Ideal.span {q}) h.symm)
theorem galCoord_mk (σ : L ≃ₐ[K] L) (p : L[X][Y]) :
    galCoord W₀ σ (CoordinateRing.mk _ p) =
      CoordinateRing.mk _ (p.map (mapRingHom (σ : L →+* L))) :=
  rfl
end Coord
section FunctionField
noncomputable def galFF (σ : L ≃ₐ[K] L) :
    (W₀.baseChange L).toAffine.FunctionField ≃+* (W₀.baseChange L).toAffine.FunctionField :=
  IsFractionRing.ringEquivOfRingEquiv (galCoord W₀ σ)
theorem galFF_algebraMap_coord (σ : L ≃ₐ[K] L) (a : (W₀.baseChange L).toAffine.CoordinateRing) :
    galFF W₀ σ (algebraMap _ (W₀.baseChange L).toAffine.FunctionField a) =
      algebraMap _ (W₀.baseChange L).toAffine.FunctionField (galCoord W₀ σ a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a
theorem galFF_algebraMap (σ : L ≃ₐ[K] L) (c : L) :
    galFF W₀ σ (algebraMap L (W₀.baseChange L).toAffine.FunctionField c) =
      algebraMap L (W₀.baseChange L).toAffine.FunctionField (σ c) := by
  have e : ∀ a : L, algebraMap L (W₀.baseChange L).toAffine.FunctionField a =
      algebraMap (W₀.baseChange L).toAffine.CoordinateRing _
        (CoordinateRing.mk _ (C (C a))) := fun a => rfl
  rw [e, e, galFF_algebraMap_coord, galCoord_mk]
  simp
theorem galFF_algebraMap_base (σ : L ≃ₐ[K] L) (k : K) :
    galFF W₀ σ (algebraMap K (W₀.baseChange L).toAffine.FunctionField k) =
      algebraMap K (W₀.baseChange L).toAffine.FunctionField k := by
  rw [IsScalarTower.algebraMap_apply K L, galFF_algebraMap, AlgEquiv.commutes]
noncomputable def galFFAlg (σ : L ≃ₐ[K] L) :
    (W₀.baseChange L).toAffine.FunctionField ≃ₐ[K] (W₀.baseChange L).toAffine.FunctionField :=
  AlgEquiv.ofRingEquiv (f := galFF W₀ σ) (galFF_algebraMap_base W₀ σ)
theorem galFF_symm_algebraMap (σ : L ≃ₐ[K] L) (c : L) :
    (galFF W₀ σ).symm (algebraMap L (W₀.baseChange L).toAffine.FunctionField c) =
      algebraMap L (W₀.baseChange L).toAffine.FunctionField (σ.symm c) := by
  rw [RingEquiv.symm_apply_eq, galFF_algebraMap, AlgEquiv.apply_symm_apply]
theorem map_galFF_curve (σ : L ≃ₐ[K] L) :
    ((W₀.baseChange L).baseChange (W₀.baseChange L).toAffine.FunctionField).map
      (galFF W₀ σ : _ →+* _) =
      (W₀.baseChange L).baseChange (W₀.baseChange L).toAffine.FunctionField := by
  have e : ∀ a : K, galFF W₀ σ (algebraMap L (W₀.baseChange L).toAffine.FunctionField
      (algebraMap K L a)) = algebraMap L _ (algebraMap K L a) := fun a => by
    rw [galFF_algebraMap, AlgEquiv.commutes]
  ext <;> exact e _
noncomputable def galConj (σ : L ≃ₐ[K] L)
    (ψ : (W₀.baseChange L).toAffine.FunctionField →ₐ[L] (W₀.baseChange L).toAffine.FunctionField) :
    (W₀.baseChange L).toAffine.FunctionField →ₐ[L] (W₀.baseChange L).toAffine.FunctionField :=
  { ((galFF W₀ σ).toRingHom.comp ψ.toRingHom).comp (galFF W₀ σ).symm.toRingHom with
    commutes' := fun c => by
      change galFF W₀ σ (ψ ((galFF W₀ σ).symm (algebraMap L _ c))) = algebraMap L _ c
      rw [galFF_symm_algebraMap, ψ.commutes, galFF_algebraMap, AlgEquiv.apply_symm_apply] }
end FunctionField
section AutPoint
variable {Fd : Type*} [Field Fd] (V : WeierstrassCurve Fd) (τ : Fd ≃+* Fd)
  (hV : V.map (τ : Fd →+* Fd) = V)
include hV in
theorem nonsingular_aut {x y : Fd} (h : V.toAffine.Nonsingular x y) :
    V.toAffine.Nonsingular (τ x) (τ y) := by
  have h1 := (Affine.map_nonsingular (W := V.toAffine) (f := (τ : Fd →+* Fd)) τ.injective x y).mpr h
  have hV' : V.toAffine.map (τ : Fd →+* Fd) = V.toAffine := hV
  rw [hV'] at h1
  exact h1
include hV in
theorem negY_aut (x y : Fd) : V.toAffine.negY (τ x) (τ y) = τ (V.toAffine.negY x y) := by
  have h1 := Affine.map_negY (W' := V.toAffine) (τ : Fd →+* Fd) x y
  have hV' : V.toAffine.map (τ : Fd →+* Fd) = V.toAffine := hV
  rw [hV'] at h1
  exact h1
include hV in
theorem addX_aut (x₁ x₂ ℓ : Fd) :
    V.toAffine.addX (τ x₁) (τ x₂) (τ ℓ) = τ (V.toAffine.addX x₁ x₂ ℓ) := by
  have h1 := Affine.map_addX (W' := V.toAffine) (τ : Fd →+* Fd) (x₁ := x₁) (x₂ := x₂) (ℓ := ℓ)
  have hV' : V.toAffine.map (τ : Fd →+* Fd) = V.toAffine := hV
  rw [hV'] at h1
  exact h1
include hV in
theorem addY_aut (x₁ x₂ y₁ ℓ : Fd) :
    V.toAffine.addY (τ x₁) (τ x₂) (τ y₁) (τ ℓ) = τ (V.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h1 := Affine.map_addY (W' := V.toAffine) (τ : Fd →+* Fd) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (ℓ := ℓ)
  have hV' : V.toAffine.map (τ : Fd →+* Fd) = V.toAffine := hV
  rw [hV'] at h1
  exact h1
variable [DecidableEq Fd]
include hV in
theorem slope_aut (x₁ x₂ y₁ y₂ : Fd) :
    V.toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ (V.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h1 := Affine.map_slope (W := V.toAffine) (τ : Fd →+* Fd) x₁ x₂ y₁ y₂
  have hV' : V.toAffine.map (τ : Fd →+* Fd) = V.toAffine := hV
  rw [hV'] at h1
  exact h1
noncomputable def autPoint : V.toAffine.Point →+ V.toAffine.Point where
  toFun P := match P with
    | 0 => 0
    | .some x y h => .some (τ x) (τ y) (nonsingular_aut V τ hV h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = V.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, Affine.Point.add_of_Y_eq (congr_arg τ hxy.1)
        (by rw [hxy.2, negY_aut V τ hV])]
    · have hxy' : ¬(τ x₁ = τ x₂ ∧ τ y₁ = V.toAffine.negY (τ x₂) (τ y₂)) := fun h =>
        hxy ⟨τ.injective h.1, τ.injective (by rw [h.2, negY_aut V τ hV])⟩
      rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      simp only [Affine.Point.some.injEq]
      exact ⟨by rw [slope_aut V τ hV, addX_aut V τ hV],
        by rw [slope_aut V τ hV, addY_aut V τ hV]⟩
end AutPoint
section Points
variable [DecidableEq L] [W₀.IsElliptic]
noncomputable def galFFPoint (σ : L ≃ₐ[K] L) :
    ((W₀.baseChange L).baseChange (W₀.baseChange L).toAffine.FunctionField).toAffine.Point →+
      ((W₀.baseChange L).baseChange (W₀.baseChange L).toAffine.FunctionField).toAffine.Point :=
  autPoint _ (galFF W₀ σ) (map_galFF_curve W₀ σ)
variable [IsAlgClosed L]
end Points
end GroundTheory.Arith.Abelian


