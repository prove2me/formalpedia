-- Prove2me | Definitions.hex_50.hex_26.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLeray
-- name    : WeilConjectures_TraceFormula_FinitenessCdCurveLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:17.191864+00:00
-- url     : https://prove2.me/theorems/5026de61-5d23-5efc-a831-88cb8e66dc4b
-- title:
--   Stalks at the generic point and short exact sequences on an integral scheme
-- statement:
--   For an integral scheme $X$ with generic point map $\eta:\operatorname{Spec}k(X)\to X$:
--   - `sfib s`: the stalk functor at a geometric point $s$; `tξ ξ` the point of the fibre of $\eta$ given by a geometric point $\xi$ of $\operatorname{Spec}k(X)$;
--   - `stalkMap_naturality`, `fiber_unit_comp_stalkMap`: naturality of the stalk map of $\eta_*$ and its compatibility with the unit of $\eta^*\dashv\eta_*$;
--   - `genericZero_kernel`, `genericZero_cokernel`: kernels (cokernels) of maps injective (surjective) on generic stalks are generically zero;
--   - `subsingleton_H_X₁`, `shortExact_cokernel`: vanishing along short exact sequences.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_ae.hex_8a.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColim
import Definitions.hex_7f.hex_c6.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSpread
import Definitions.hex_d5.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessCdField

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks at the generic point and short exact sequences on an integral scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale Abelian TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Chase

variable {X : Scheme.{0}}

lemma subsingleton_H_X₁ {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
    (n : ℕ) [Subsingleton (S.X₃.H n)] [Subsingleton (S.X₂.H (n + 1))] :
    Subsingleton (S.X₁.H (n + 1)) := by
  refine ⟨fun x y ↦ ?_⟩
  have h : ∀ z : S.X₁.H (n + 1), z = 0 := fun z ↦ by
    obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _) rfl
    rw [← hz₃, Subsingleton.elim z₃ 0, Ext.zero_comp]
  rw [h x, h y]

lemma shortExact_cokernel {A B : SmallEtaleAbelianSheaf X} (f : A ⟶ B) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_cokernel f

end Chase

variable {X : Scheme.{0}} [IsIntegral X]

/-- The stalk functor at a geometric point `s`. -/
abbrev sfib {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ X) :
    SmallEtaleAbelianSheaf X ⥤ Ab.{1} :=
  (Scheme.pointSmallEtale s).sheafFiber

/-- The point of the fibre of the generic point map given by a geometric point `ξ` of `Spec k(X)`. -/
abbrev tξ {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField) :
    FibPt (genericMap X) (ξ ≫ genericMap X) := ⟨ξ, rfl⟩

lemma stalkMap_naturality {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField)
    {H H' : SmallEtaleAbelianSheaf (Spec X.functionField)} (φ : H ⟶ H') :
    (sfib (ξ ≫ genericMap X)).map ((smallEtalePushforward (genericMap X)).map φ) ≫
        stalkMap (genericMap X) (ξ ≫ genericMap X) H' (tξ ξ) =
      stalkMap (genericMap X) (ξ ≫ genericMap X) H (tξ ξ) ≫ (sfib ξ).map φ := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun V x ↦ ?_)
  change (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫
      (Scheme.pointSmallEtale _).presheafFiber.map ((smallEtalePushforward _).map φ).hom ≫ _ =
    (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫ _ ≫
      (Scheme.pointSmallEtale ξ).presheafFiber.map φ.hom
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, toPresheafFiber_stalkMap,
    toPresheafFiber_stalkMap_assoc, GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

lemma fiber_unit_comp_stalkMap {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField) (F : SmallEtaleAbelianSheaf X) :
    (sfib (ξ ≫ genericMap X)).map
        ((smallEtalePullbackPushforwardAdjunction (genericMap X)).unit.app F) ≫
      stalkMap (genericMap X) (ξ ≫ genericMap X)
        ((smallEtalePullback (genericMap X)).obj F) (tξ ξ) =
      (sheafFiberPullbackIso (genericMap X) ξ).hom.app F := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun V x ↦ ?_)
  refine Eq.trans ?_ (toPresheafFiber_sheafFiberPullbackIso_hom (genericMap X) ξ F V x).symm
  change (Scheme.pointSmallEtale _).toPresheafFiber V x F.obj ≫
      (Scheme.pointSmallEtale _).presheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction (genericMap X)).unit.app F).hom ≫ _ = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  exact congrArg (fun φ ↦ _ ≫ φ) (toPresheafFiber_stalkMap (genericMap X) (ξ ≫ genericMap X)
    ((smallEtalePullback (genericMap X)).obj F) (tξ ξ) V x)

variable {k : Type} [Field k] (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

omit [SmoothOfRelativeDimension 1 c] in

lemma genericZero_kernel {A B : SmallEtaleAbelianSheaf X} (u : A ⟶ B)
    (hu : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω]
      (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField),
      Function.Injective ((sfib (ξ ≫ genericMap X)).map u).hom) :
    GenericZero X (kernel u) := by
  intro Ω _ _ ξ
  have hm : Mono ((sfib (ξ ≫ genericMap X)).map (kernel.ι u)) :=
    (sfib (ξ ≫ genericMap X)).map_mono _
  have e : ∀ z, ((sfib (ξ ≫ genericMap X)).map u).hom
      (((sfib (ξ ≫ genericMap X)).map (kernel.ι u)).hom z) = 0 := fun z ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp,
      kernel.condition, Functor.map_zero]
    rfl
  exact ⟨fun a b ↦ (AddCommGrpCat.mono_iff_injective _).1 hm (hu Ω ξ ((e a).trans (e b).symm))⟩

omit [SmoothOfRelativeDimension 1 c] in

lemma genericZero_cokernel {A B : SmallEtaleAbelianSheaf X} (u : A ⟶ B)
    (hu : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω]
      (ξ : Spec (CommRingCat.of Ω) ⟶ Spec X.functionField),
      Function.Surjective ((sfib (ξ ≫ genericMap X)).map u).hom) :
    GenericZero X (cokernel u) := by
  intro Ω _ _ ξ
  have he : Epi ((sfib (ξ ≫ genericMap X)).map (cokernel.π u)) :=
    (sfib (ξ ≫ genericMap X)).map_epi _
  have h0 : ∀ z : ToType ((sfib (ξ ≫ genericMap X)).obj (cokernel u)), z = 0 := fun z ↦ by
    obtain ⟨w, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 he z
    obtain ⟨v, rfl⟩ := hu Ω ξ w
    rw [← AddMonoidHom.comp_apply, ← AddCommGrpCat.hom_comp, ← Functor.map_comp,
      cokernel.condition, Functor.map_zero]
    rfl
  exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

section Leray

variable [IsAlgClosed k] [Algebra (RatFunc k) X.functionField]
  [FiniteDimensional (RatFunc k) X.functionField]

variable (ℓ : ℕ) [Fact ℓ.Prime] {ζ : X.functionField} (hζ : IsPrimitiveRoot ζ ℓ)

attribute [local instance] Ext.subsingleton_of_injective

end Leray

end WeilConjectures.TraceFormula.Finiteness


