-- Prove2me | Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
-- name    : WeilConjectures_Etale_FiniteBaseChangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:12:42.941372+00:00
-- url     : https://prove2.me/theorems/ed85e6a0-c89d-59e8-8274-5af4b9f135ac
-- title:
--   Proper base change for finite morphisms
-- statement:
--   For a cartesian square $Y'=Y\times_XX'$ with $f:Y\to X$ finite, the base change morphism $g^{*}f_*\to f'_*g'^{*}$ of functors on abelian étale sheaves is an isomorphism (instance `isIso_bcMap`; `bcIso` is the isomorphism). The proof checks bijectivity on the stalk at every geometric point with algebraically closed residue field (`bijective_sheafFiber_bcMap`) and uses the conservativity of these points.
--
--   **Formalization Note.** `bijective_sheafFiber_bcMap` is proved under `set_option maxHeartbeats 800000`. This is the heavy companion of the bundle defining the base change morphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_99.hex_d9.Thm_WeilConjectures_Etale_stalkHom_bcMap
import Theorems.hex_47.hex_46.Thm_WeilConjectures_Etale_stalkHom_injective
import Theorems.hex_5b.hex_e3.Thm_WeilConjectures_Etale_stalkHom_surjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Proper base change for finite morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

section Stalk

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ X')

variable [IsFinite f]

set_option maxHeartbeats 800000 in

lemma bijective_sheafFiber_bcMap (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G)) := by
  have : IsFinite f' := MorphismProperty.of_isPullback (P := @IsFinite) h ‹_›
  have hχg : Function.Bijective ((sheafFiberPullbackIso g s').hom.app
      ((smallEtalePushforward f).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hS : Function.Bijective (stalkHom f' s' ((smallEtalePullback g').obj G)) :=
    ⟨stalkHom_injective _, stalkHom_surjective _⟩
  have hT : Function.Bijective (stalkHom f (s' ≫ g) G) :=
    ⟨stalkHom_injective G, stalkHom_surjective G⟩
  have hR := (bijective_pi_map (fun t' : FibPt f' s' ↦
      ⇑(ConcreteCategory.hom ((sheafFiberPullbackIso g' t'.1).hom.app G)))
      (fun t' ↦ ConcreteCategory.bijective_of_isIso _)).comp
    ((bijective_comp_equiv (fibPtEquiv h s')
      (fun t : FibPt f (s' ≫ g) ↦ ToType ((Scheme.pointSmallEtale t.1).sheafFiber.obj G))).comp hT)
  have hR' : Function.Bijective (fun z ↦ stalkHom f' s' ((smallEtalePullback g').obj G)
      ((Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G)
        ((sheafFiberPullbackIso g s').hom.app ((smallEtalePushforward f).obj G) z))) := by
    have heq : (fun z ↦ stalkHom f' s' ((smallEtalePullback g').obj G)
        ((Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G)
          ((sheafFiberPullbackIso g s').hom.app ((smallEtalePushforward f).obj G) z))) =
        (fun (w : ∀ t' : FibPt f' s', ToType ((Scheme.pointSmallEtale (t'.1 ≫ g')).sheafFiber.obj
            G)) (a : FibPt f' s') ↦ (sheafFiberPullbackIso g' a.1).hom.app G (w a)) ∘
          (fun (w : ∀ t : FibPt f (s' ≫ g), ToType ((Scheme.pointSmallEtale t.1).sheafFiber.obj G))
            (a : FibPt f' s') ↦ w (fibPtEquiv h s' a)) ∘ (stalkHom f (s' ≫ g) G) :=
      funext fun z ↦ funext fun t' ↦ stalkHom_bcMap h s' G z t'
    rw [heq]
    exact hR
  have h1 := (Function.Bijective.of_comp_iff' hS (fun z ↦
    (Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G)
      ((sheafFiberPullbackIso g s').hom.app ((smallEtalePushforward f).obj G) z))).1 hR'
  exact (Function.Bijective.of_comp_iff (fun y ↦
    (Scheme.pointSmallEtale s').sheafFiber.map ((bcMap h).app G) y) hχg).1 h1

end Stalk

/-- For finite `f`, the base change morphism is an isomorphism. Registered as an instance. -/
instance isIso_bcMap [IsFinite f] : IsIso (bcMap h) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : X' ↦ algPt X' t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default X' t⟩)
  have hG : ∀ G, IsIso ((bcMap h).app G) := by
    intro G
    have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X' ↦
        Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t)))).FullSubcategory,
        IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map ((bcMap h).app G)) := by
      rintro ⟨_, ⟨t⟩⟩
      change IsIso ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt X' t))).sheafFiber.map
        ((bcMap h).app G))
      rw [isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
      exact bijective_sheafFiber_bcMap h (algPt X' t) G
    exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _
  exact NatIso.isIso_of_isIso_app _

/-- For finite `f`, the base change isomorphism `g^* f_* ≅ f'_* g'^*`. -/
def bcIso [IsFinite f] : smallEtalePushforward f ⋙ smallEtalePullback g ≅
    smallEtalePullback g' ⋙ smallEtalePushforward f' :=
  asIso (bcMap h)

end WeilConjectures.Etale


