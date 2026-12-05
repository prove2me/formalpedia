-- Prove2me | Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
-- name    : WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:09.526592+00:00
-- url     : https://prove2.me/theorems/c01cc1ce-2b8f-5bbd-a01e-44a18d0ed913
-- title:
--   Base change of étale sites along a cartesian square with an étale side
-- statement:
--   Let $i:U\to X$ be étale, $f:Y\to X$, and $P$ with $p:P\to U$, $g:P\to Y$ étale forming a cartesian square. `shriekCartesianSiteIso`: the functors of small étale sites $U_{\mathrm{et}}\to Y_{\mathrm{et}}$ "base change along $p$, then compose with $g$" and "compose with $i$, then base change along $f$" are isomorphic.
-- source:
--   Auxiliary material of this formalization (étale sites), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of étale sites along a cartesian square with an étale side -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
universe u
variable {X Y U : Scheme.{u}} (i : U ⟶ X) [Etale i] (f : Y ⟶ X)

/-- For a cartesian square with étale sides, base change then composition agrees with composition then base change on small étale sites. -/
def shriekCartesianSiteIso
    {P : Scheme.{u}} (p : P ⟶ U) (g : P ⟶ Y) [Etale g]
    (H : IsPullback p g i f) :
    smallEtaleBaseChange p ⋙ etaleMap g ≅
      etaleMap i ⋙ smallEtaleBaseChange f := by
  refine NatIso.ofComponents (fun V =>
    MorphismProperty.Over.isoMk
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
      ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback
      ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_snd) ?_
  intro V W a
  apply MorphismProperty.Over.Hom.ext
  have hαcompat :
      (pullback.fst V.hom p ≫ a.left) ≫ W.hom =
        pullback.snd V.hom p ≫ p := by
    calc
      (pullback.fst V.hom p ≫ a.left) ≫ W.hom =
          pullback.fst V.hom p ≫ (a.left ≫ W.hom) :=
        Category.assoc _ _ _
      _ = pullback.fst V.hom p ≫ V.hom :=
        congrArg (fun k => pullback.fst V.hom p ≫ k) a.w
      _ = pullback.snd V.hom p ≫ p :=
        pullback.condition
  have hβcompat :
      (pullback.fst (V.hom ≫ i) f ≫ a.left) ≫ (W.hom ≫ i) =
        pullback.snd (V.hom ≫ i) f ≫ f := by
    calc
      (pullback.fst (V.hom ≫ i) f ≫ a.left) ≫ (W.hom ≫ i) =
          (pullback.fst (V.hom ≫ i) f ≫ (a.left ≫ W.hom)) ≫ i := by
        simp only [Category.assoc]
      _ = (pullback.fst (V.hom ≫ i) f ≫ V.hom) ≫ i :=
        congrArg (fun k => (pullback.fst (V.hom ≫ i) f ≫ k) ≫ i) a.w
      _ = pullback.snd (V.hom ≫ i) f ≫ f := by
        rw [Category.assoc, pullback.condition]
  let α : pullback V.hom p ⟶
      pullback W.hom p :=
    pullback.lift (pullback.fst V.hom p ≫ a.left)
      (pullback.snd V.hom p) hαcompat
  let β : pullback (V.hom ≫ i) f ⟶ pullback (W.hom ≫ i) f :=
    pullback.lift (pullback.fst (V.hom ≫ i) f ≫ a.left)
      (pullback.snd (V.hom ≫ i) f) hβcompat
  let cV : pullback V.hom p ≅ pullback (V.hom ≫ i) f :=
    ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback
  let cW : pullback W.hom p ≅ pullback (W.hom ≫ i) f :=
    ((IsPullback.of_hasPullback W.hom p).paste_vert H).isoPullback
  have hα₁ : α ≫ pullback.fst W.hom p =
      pullback.fst V.hom p ≫ a.left :=
    pullback.lift_fst (pullback.fst V.hom p ≫ a.left)
      (pullback.snd V.hom p) hαcompat
  have hα₂ : α ≫ pullback.snd W.hom p =
      pullback.snd V.hom p :=
    pullback.lift_snd (pullback.fst V.hom p ≫ a.left)
      (pullback.snd V.hom p) hαcompat
  have hβ₁ : β ≫ pullback.fst (W.hom ≫ i) f =
      pullback.fst (V.hom ≫ i) f ≫ a.left :=
    pullback.lift_fst (pullback.fst (V.hom ≫ i) f ≫ a.left)
      (pullback.snd (V.hom ≫ i) f) hβcompat
  have hβ₂ : β ≫ pullback.snd (W.hom ≫ i) f =
      pullback.snd (V.hom ≫ i) f :=
    pullback.lift_snd (pullback.fst (V.hom ≫ i) f ≫ a.left)
      (pullback.snd (V.hom ≫ i) f) hβcompat
  have hcV₁ : cV.hom ≫ pullback.fst (V.hom ≫ i) f =
      pullback.fst V.hom p :=
    ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_fst
  have hcV₂ : cV.hom ≫ pullback.snd (V.hom ≫ i) f =
      pullback.snd V.hom p ≫ g :=
    ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_snd
  have hcW₁ : cW.hom ≫ pullback.fst (W.hom ≫ i) f =
      pullback.fst W.hom p :=
    ((IsPullback.of_hasPullback W.hom p).paste_vert H).isoPullback_hom_fst
  have hcW₂ : cW.hom ≫ pullback.snd (W.hom ≫ i) f =
      pullback.snd W.hom p ≫ g :=
    ((IsPullback.of_hasPullback W.hom p).paste_vert H).isoPullback_hom_snd
  change
    α ≫ cW.hom = cV.hom ≫ β
  apply pullback.hom_ext
  · calc
      α ≫ cW.hom ≫ pullback.fst (W.hom ≫ i) f =
          α ≫ (cW.hom ≫ pullback.fst (W.hom ≫ i) f) := rfl
      _ = α ≫ pullback.fst W.hom p :=
        congrArg (fun k => α ≫ k) hcW₁
      _ = pullback.fst V.hom p ≫ a.left := hα₁
      _ = (cV.hom ≫ pullback.fst (V.hom ≫ i) f) ≫ a.left :=
        congrArg (fun k => k ≫ a.left) hcV₁.symm
      _ = cV.hom ≫ (pullback.fst (V.hom ≫ i) f ≫ a.left) :=
        Category.assoc cV.hom (pullback.fst (V.hom ≫ i) f) a.left
      _ = cV.hom ≫ (β ≫ pullback.fst (W.hom ≫ i) f) :=
        congrArg (fun k => cV.hom ≫ k) hβ₁.symm
      _ = cV.hom ≫ β ≫ pullback.fst (W.hom ≫ i) f := rfl
  · calc
      α ≫ cW.hom ≫ pullback.snd (W.hom ≫ i) f =
          α ≫ (cW.hom ≫ pullback.snd (W.hom ≫ i) f) := rfl
      _ = α ≫ (pullback.snd W.hom p ≫ g) :=
        congrArg (fun k => α ≫ k) hcW₂
      _ = pullback.snd V.hom p ≫ g :=
        congrArg (fun k => k ≫ g) hα₂
      _ = cV.hom ≫ pullback.snd (V.hom ≫ i) f := hcV₂.symm
      _ = cV.hom ≫ (β ≫ pullback.snd (W.hom ≫ i) f) :=
        congrArg (fun k => cV.hom ≫ k) hβ₂.symm
      _ = cV.hom ≫ β ≫ pullback.snd (W.hom ≫ i) f := rfl

end WeilConjectures.CurveTrace.ParallelComponents.Pasting


