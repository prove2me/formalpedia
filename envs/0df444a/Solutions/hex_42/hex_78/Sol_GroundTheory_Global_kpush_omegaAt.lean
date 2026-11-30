-- Prove2me | solution 1 for GroundTheory.Global.kpush_omegaAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:29.658414+00:00
-- url     : https://prove2.me/submissions/a11a948e-80a8-4a0c-bf5a-78dded9d6598

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Theorems.hex_f0.hex_e3.Thm_GroundTheory_Global_kpush_D
import Theorems.hex_58.hex_f7.Thm_GroundTheory_Global_kpush_smul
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
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] {L L' : Type*} [Field L] [Algebra F L] [Field L'] [Algebra F L']
variable (E : WeierstrassCurve F) [DecidableEq L] [DecidableEq L']
namespace GroundTheory.Global
theorem _root_.solution (σ : L →ₐ[F] L') (P : (E.baseChange L).toAffine.Point) :
    kpush σ (omegaAt E P) = omegaAt E (Point.map σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · show kpush σ (omegaAt E 0) = omegaAt E (Point.map σ 0)
    rw [map_zero, omegaAt_zero, omegaAt_zero, map_zero]
  · rw [Point.map_some]
    obtain ⟨s, t⟩ := omegaAt_some_spec E h
    have c1 : (E.baseChange L').a₁ = σ (E.baseChange L).a₁ := (σ.commutes E.a₁).symm
    have c2 : (E.baseChange L').a₂ = σ (E.baseChange L).a₂ := (σ.commutes E.a₂).symm
    have c3 : (E.baseChange L').a₃ = σ (E.baseChange L).a₃ := (σ.commutes E.a₃).symm
    have c4 : (E.baseChange L').a₄ = σ (E.baseChange L).a₄ := (σ.commutes E.a₄).symm
    refine (omegaAt_some_eq E _ ?_ ?_).symm
    · rw [c1, c3, ← kpush_D, ← s, kpush_smul]
      simp only [map_add, map_mul, map_ofNat]
    · rw [c1, c2, c4, ← kpush_D, ← t, kpush_smul]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
end GroundTheory.Global
