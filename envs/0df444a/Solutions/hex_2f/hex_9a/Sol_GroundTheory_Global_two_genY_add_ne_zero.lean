-- Prove2me | solution 1 for GroundTheory.Global.two_genY_add_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:28.364223+00:00
-- url     : https://prove2.me/submissions/68ff4b26-034e-4403-8fb3-ef0ae6ea7c22

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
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



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
open scoped Polynomial.Bivariate
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F)
namespace GroundTheory.Global
theorem _root_.solution [E.IsElliptic] :
    (2 : E.toAffine.FunctionField) * genY E + algebraMap F _ E.a₁ * genX E +
      algebraMap F _ E.a₃ ≠ 0 := by
  intro h
  set A := E.toAffine.CoordinateRing
  set K := E.toAffine.FunctionField
  have key : (C E.a₁ * X + C E.a₃ : F[X]) • (1 : A) +
      (2 : F[X]) • WeierstrassCurve.Affine.CoordinateRing.mk E.toAffine Y = 0 := by
    apply IsFractionRing.injective A K
    rw [map_zero, ← h]
    simp only [Algebra.smul_def, mul_one, map_add, map_mul, ← IsScalarTower.algebraMap_apply,
      genX_eq, genY, map_ofNat]
    rw [IsScalarTower.algebraMap_apply F F[X] K, IsScalarTower.algebraMap_apply F F[X] K,
      Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  obtain ⟨h1, h2⟩ := WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero key
  have h2F : (2 : F) = 0 := by
    have := congrArg (coeff · 0) h2
    simpa using this
  have ha₁ : E.a₁ = 0 := by
    have := congrArg (coeff · 1) h1
    simpa using this
  have ha₃ : E.a₃ = 0 := by
    have := congrArg (coeff · 0) h1
    simpa using this
  have hΔ : E.Δ = 0 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha₁, ha₃]
    linear_combination (-8 * E.a₂ ^ 2 * (4 * E.a₂ * E.a₆ - E.a₄ ^ 2) - 32 * E.a₄ ^ 3 -
      216 * E.a₆ ^ 2 + 144 * E.a₂ * E.a₄ * E.a₆) * h2F
  exact not_isUnit_zero (hΔ ▸ E.isUnit_Δ)
end GroundTheory.Global
