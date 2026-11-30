-- Prove2me | Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:44.004473+00:00
-- url     : https://prove2.me/theorems/ae784e59-2b42-5ff6-8574-6c8fef876734
-- title:
--   Weil Fixed Field
-- statement:
--   Definitions and structural lemmas for Weil Fixed Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilFixedField.lean

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_b7.hex_63.Thm_GroundTheory_Arith_Abelian_translate_injective
import Theorems.hex_2d.hex_0e.Thm_GroundTheory_Arith_Abelian_translate_mulPullback_of_zsmul_eq_zero
import Theorems.hex_f5.hex_3b.Thm_GroundTheory_Arith_Abelian_translate_translate
import Theorems.hex_5c.hex_b5.Thm_GroundTheory_Arith_Abelian_translate_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
noncomputable abbrev mulPullbackField {n : ℤ} (hn0 : n ≠ 0) :
    IntermediateField F W.toAffine.FunctionField :=
  (mulPullback W n hn0).fieldRange
noncomputable def translateEquiv {n : ℤ} (hn0 : n ≠ 0) (S : W.toAffine.Point) (hS : n • S = 0) :
    W.toAffine.FunctionField ≃ₐ[mulPullbackField W hn0] W.toAffine.FunctionField :=
  AlgEquiv.ofRingEquiv (f := {
      toFun := translate W S
      invFun := translate W (-S)
      left_inv := fun f => by rw [translate_translate, neg_add_cancel, translate_zero]; rfl
      right_inv := fun f => by rw [translate_translate, add_neg_cancel, translate_zero]; rfl
      map_mul' := map_mul (translate W S)
      map_add' := map_add (translate W S) }) (by
    rintro ⟨m, hm⟩
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.mp hm
    exact translate_mulPullback_of_zsmul_eq_zero W hn0 hS f)
noncomputable def torsionTranslations {n : ℤ} (hn0 : n ≠ 0) :
    Subgroup (W.toAffine.FunctionField ≃ₐ[mulPullbackField W hn0] W.toAffine.FunctionField) where
  carrier := {σ | ∃ S : W.toAffine.Point, n • S = 0 ∧ ∀ f, σ f = translate W S f}
  mul_mem' := by
    rintro σ τ ⟨S, hS, hσ⟩ ⟨T, hT, hτ⟩
    refine ⟨S + T, by rw [smul_add, hS, hT, add_zero], fun f => ?_⟩
    rw [AlgEquiv.mul_apply, hτ, hσ, translate_translate]
  one_mem' := ⟨0, smul_zero n, fun f => by rw [translate_zero]; rfl⟩
  inv_mem' := by
    rintro σ ⟨S, hS, hσ⟩
    refine ⟨-S, by rw [smul_neg, hS, neg_zero], fun f => ?_⟩
    apply (translate_injective W S)
    rw [← hσ, translate_translate, add_neg_cancel, translate_zero, AlgHom.id_apply]
    exact σ.apply_symm_apply f
end GroundTheory.Arith.Abelian


