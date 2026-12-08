-- Prove2me | Definitions.hex_cc.hex_25.Def_TorsionConjecture_TorsionPoints_arithmeticAction_v2
-- name    : TorsionConjecture_TorsionPoints_arithmeticAction_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:08.493665+00:00
-- url     : https://prove2.me/theorems/cc25f9b7-d180-5172-8602-a046c557be59
-- title:
--   Galois action on geometric points
-- statement:
--   The action of an automorphism of the algebraic closure over $K$ on the geometric points of an abelian variety.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:61

import Mathlib
import Definitions.hex_82.hex_0d.Def_TorsionConjecture_TorsionPoints_GeometricPoint_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Common.AbelianSetting.Ground} (X : ℕ) (A B : AbelianVariety K)

variable {A} in
def arithmeticAction (s : Common.AbelianSetting.Algebraic ≃ₐ[K] Common.AbelianSetting.Algebraic) (P : GeometricPoint A) : GeometricPoint A :=
  (Over.homMk (Common.AbelianSetting.specMap (s : Common.AbelianSetting.Algebraic →+* Common.AbelianSetting.Algebraic)) (by
    simp only [Over.mk_hom, Common.AbelianSetting.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (Common.AbelianSetting.specMap (algebraMap K Common.AbelianSetting.Algebraic)) ⟶ Over.mk (Common.AbelianSetting.specMap (algebraMap K Common.AbelianSetting.Algebraic))) ≫ P


