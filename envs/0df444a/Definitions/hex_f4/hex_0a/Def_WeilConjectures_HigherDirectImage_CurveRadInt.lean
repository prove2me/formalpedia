-- Prove2me | Definitions.hex_f4.hex_0a.Def_WeilConjectures_HigherDirectImage_CurveRadInt
-- name    : WeilConjectures_HigherDirectImage_CurveRadInt
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T18:23:40.118833+00:00
-- url     : https://prove2.me/theorems/f40a046a-4c95-5a17-b5d1-866e32c6e17c
-- title:
--   The unit along a universal homeomorphism
-- statement:
--   For $g:Y\to X$ integral, universally injective and surjective, the unit $F\to g_*g^*F$ is an isomorphism (instance `isIso_unit_integral`), since its stalks are bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), p. 65. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c8.hex_6c.Def_WeilConjectures_HigherDirectImage_CurveRadIntStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The unit along a universal homeomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

variable [IsIntegralHom g] [UniversallyInjective g] [Surjective g]

lemma bijective_sheafFiber_unit_integral {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (F : SmallEtaleAbelianSheaf X) :
    Function.Bijective ((Scheme.pointSmallEtale s).sheafFiber.map
      ((smallEtalePullbackPushforwardAdjunction g).unit.app F)) := by
  obtain ⟨⟨t₀, rfl⟩⟩ := nonempty_fibPt_integral g s
  have hiso : Function.Bijective ((sheafFiberPullbackIso g t₀).hom.app F) :=
    ConcreteCategory.bijective_of_isIso _
  have e : (stalkMap g (t₀ ≫ g) ((smallEtalePullback g).obj F) ⟨t₀, rfl⟩) ∘
      ((Scheme.pointSmallEtale (t₀ ≫ g)).sheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction g).unit.app F)) =
      (sheafFiberPullbackIso g t₀).hom.app F := funext (stalkMap_unit g t₀ F)
  have hev : Function.Bijective
      (stalkMap g (t₀ ≫ g) ((smallEtalePullback g).obj F) ⟨t₀, rfl⟩) :=
    ⟨stalkMap_injective_integral g _ _ _, Function.Surjective.of_comp (e ▸ hiso.2)⟩
  exact (Function.Bijective.of_comp_iff' hev _).1 (e ▸ hiso)

/-- The unit `F → g_* g^* F` is an isomorphism for a universal homeomorphism. Registered as an instance. -/
instance isIso_unit_integral (F : SmallEtaleAbelianSheaf X) :
    IsIso ((smallEtalePullbackPushforwardAdjunction g).unit.app F) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : X ↦ algPt X t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default X t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map
        ((smallEtalePullbackPushforwardAdjunction g).unit.app F)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{u, u + 1}
      (Scheme.pointSmallEtale (algPt X t))).sheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction g).unit.app F))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact bijective_sheafFiber_unit_integral g (algPt X t) F
  exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _

end WeilConjectures.HigherDirectImage.Res


