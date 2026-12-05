-- Prove2me | Definitions.hex_c7.hex_c8.Def_WeilConjectures_P1Proper_N18Finite
-- name    : WeilConjectures_P1Proper_N18Finite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:10:26.904403+00:00
-- url     : https://prove2.me/theorems/c7c85148-e2ee-5797-8f99-5ff1399de5c8
-- title:
--   Pushforward along a finite morphism and injective resolutions
-- statement:
--   For $i$ finite, $i_*$ is additive, preserves injectives, and `pushResolution` maps an injective resolution of $G$ to one of $i_*G$. If $f_*\circ i_*$ preserves homology, then $R^{n+1}f_*(i_*G)=0$. Additive functors preserving homology preserve exactness of complexes, and this is invariant under isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cd.hex_8b.Def_WeilConjectures_Etale_FiniteCohomology
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a finite morphism and injective resolutions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.N18

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Vanish

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

lemma exactAt_map_of_preservesHomology {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {K : CochainComplex C ℕ} {n : ℕ}
    (h : K.ExactAt n) : ((F.mapHomologicalComplex _).obj K).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff] at h ⊢
  exact h.map F

end Vanish

section Push

variable {D Y : Scheme.{u}} (i : D ⟶ Y)

/-- Pushforward along a finite morphism is additive. Registered as an instance. -/
instance pushforward_additive_N18 : (smallEtalePushforward i).Additive :=
  have : (smallEtalePushforward i).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction i).isRightAdjoint
  Functor.additive_of_preserves_binary_products _

lemma injective_pushforward (I : SmallEtaleAbelianSheaf D) [Injective I] :
    Injective ((smallEtalePushforward i).obj I) :=
  (smallEtalePullbackPushforwardAdjunction i).map_injective _ inferInstance

variable [(smallEtalePushforward i).PreservesHomology]

/-- The pushforward of an injective resolution along a finite morphism. -/
def pushResolution {G : SmallEtaleAbelianSheaf D} (R : InjectiveResolution G) :
    InjectiveResolution ((smallEtalePushforward i).obj G) where
  cocomplex := ((smallEtalePushforward i).mapHomologicalComplex _).obj R.cocomplex
  injective n := injective_pushforward i (R.cocomplex.X n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (smallEtalePushforward i) _ 0).inv.app G ≫
    ((smallEtalePushforward i).mapHomologicalComplex _).map R.ι
  quasiIso := inferInstance

variable {X : Scheme.{u}} (f : Y ⟶ X)

theorem isZero_higherDirectImage_pushforward
    [(smallEtalePushforward i ⋙ smallEtalePushforward f).PreservesHomology]
    (G : SmallEtaleAbelianSheaf D) (n : ℕ) :
    IsZero ((higherDirectImage f (n + 1)).obj ((smallEtalePushforward i).obj G)) := by
  let R := injectiveResolution G
  refine IsZero.of_iso ?_ (higherDirectImageIsoHomology f (pushResolution i R) n)
  exact (exactAt_map_of_preservesHomology (smallEtalePushforward i ⋙ smallEtalePushforward f)
    (R.cocomplex_exactAt_succ n)).isZero_homology

lemma preservesHomology_of_iso {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    {F F' : C ⥤ E} [F.Additive] [F'.Additive] (e : F ≅ F') [F.PreservesHomology] :
    F'.PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS ↦
    (ShortComplex.exact_iff_of_iso (S.mapNatIso e)).1 (hS.map F)

end Push

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [IsFinite f]

end BaseChange

end WeilConjectures.P1Proper.N18


