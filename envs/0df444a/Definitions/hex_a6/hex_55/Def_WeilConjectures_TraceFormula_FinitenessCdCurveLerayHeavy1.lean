-- Prove2me | Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:36.883848+00:00
-- url     : https://prove2.me/theorems/a6558db3-2d54-56d0-9ea0-87b2333a5bbf
-- title:
--   The unit of the generic point adjunction is bijective on generic stalks
-- statement:
--   For $X$ integral and smooth of relative dimension 1 over a field, the unit $F\to\eta_*\eta^*F$ is bijective on every geometric stalk at the generic point (`bijective_fiber_unit`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_03.hex_67.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_stalkMap_generic
import Definitions.hex_50.hex_26.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The unit of the generic point adjunction is bijective on generic stalks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X]

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

include c in

theorem bijective_fiber_unit {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField) (F : SmallEtaleAbelianSheaf X) :
    Function.Bijective ((sfib (ξ ≫ genericMap X)).map
      ((smallEtalePullbackPushforwardAdjunction (genericMap X)).unit.app F)).hom := by
  have hs := WeilConjectures.TraceFormula.Finiteness.bijective_stalkMap_generic c ξ ((smallEtalePullback (genericMap X)).obj F)
  have hc : Function.Bijective ((sheafFiberPullbackIso (genericMap X) ξ).hom.app F).hom :=
    ((forget Ab.{1}).mapIso ((sheafFiberPullbackIso (genericMap X) ξ).app F)).toEquiv.bijective
  rw [← fiber_unit_comp_stalkMap] at hc
  refine ⟨fun a b h ↦ hc.1 ?_, fun y ↦ ?_⟩
  · rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact congrArg _ h
  · obtain ⟨x, hx⟩ := hc.2 ((stalkMap (genericMap X) (ξ ≫ genericMap X)
      ((smallEtalePullback (genericMap X)).obj F) (tξ ξ)).hom y)
    exact ⟨x, hs.1 hx⟩

section Leray

variable [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)

attribute [local instance] Ext.subsingleton_of_injective

end Leray

end WeilConjectures.TraceFormula.Finiteness


