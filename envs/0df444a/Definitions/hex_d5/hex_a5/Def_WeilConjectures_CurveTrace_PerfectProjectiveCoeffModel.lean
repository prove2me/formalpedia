-- Prove2me | Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel
-- name    : WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:39:21.816149+00:00
-- url     : https://prove2.me/theorems/d5a5424a-e898-5dfa-a1fb-d4dadf61c9f7
-- title:
--   Tensoring with a fixed module
-- statement:
--   `extensionFunctor N`: $P\mapsto P\otimes_RN$ on $R$-modules, additive (instance).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tensoring with a fixed module -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ProjectiveCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] (N : Type 1) [AddCommGroup N] [Module R N]

/-- The functor of tensoring with a fixed module. -/
def extensionFunctor : ModuleCat.{1} R ⥤ ModuleCat.{1} R where
  obj P := ModuleCat.of R (P ⊗[R] N)
  map a := ModuleCat.ofHom (TensorProduct.map a.hom LinearMap.id)
  map_id P := by ext x y; rfl
  map_comp a b := by ext x y; rfl

/-- Tensoring with a fixed module is additive. Registered as an instance. -/
instance extensionFunctor_additive : (extensionFunctor (R := R) N).Additive where
  map_add := by
    intro P Q a b
    apply ModuleCat.hom_ext
    change TensorProduct.map (a.hom + b.hom) (LinearMap.id : N →ₗ[R] N) = _
    exact TensorProduct.map_add_left _ _ _

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

end WeilConjectures.CurveTrace.ProjectiveCoeff

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.GroupNative
variable {X : Scheme.{0}} (n : ℕ)
  {M N : ModuleCat.{1} (ZMod n)}
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]
  [Module.Finite (ZMod n) N] [Module.Projective (ZMod n) N]

end WeilConjectures.CurveTrace.ProjectiveCoeff.GroupNative


