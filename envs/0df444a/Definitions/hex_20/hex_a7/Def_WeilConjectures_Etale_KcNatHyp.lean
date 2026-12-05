-- Prove2me | Definitions.hex_20.hex_a7.Def_WeilConjectures_Etale_KcNatHyp
-- name    : WeilConjectures_Etale_KcNatHyp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:33.717237+00:00
-- url     : https://prove2.me/theorems/20a722a7-a092-51e2-bd22-be060fc54dda
-- title:
--   Abstract shapes of the natural chart-trace identity and of the corner identification
-- statement:
--   Abstract categorical conditions used to state the comparison of chart traces through a finite corner:\n* `KcNatHyp … T T'` says that $T'$ equals the composite of the identification `coh'`, $E$ applied to a corner isomorphism `cor`, the inverse identification `coh`, the map induced by $q$, and $T$, as natural transformations indexed by $\nu\in\mathbb N$.\n* `KcCornerHyp … ν κ` says that $\kappa$ is (heterogeneously) equal to $E$ of the component at $\nu$ of `cor`.\n* `specAlgebraMap K A` is the map $\operatorname{Spec}A\to\operatorname{Spec}K$ of a $K$-algebra $A$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Abstract shapes of the natural chart-trace identity and of the corner identification -/

set_option autoImplicit false

open CategoryTheory

namespace WeilConjectures.Etale

/-- `T'` equals `coh'`, then `E` of the corner isomorphism `cor`, then `coh⁻¹`, then the map induced by `q`, then `T`. -/
def KcNatHyp {V C' C P' P S : Type*} [Category V] [Category C'] [Category C] [Category P']
    [Category P] [Category S]
    (L : ℕ ⥤ V) (cs' : V ⥤ C') (cs : V ⥤ C) (j'! : C' ⥤ P') (j! : C ⥤ P) (Fm : C' ⥤ C)
    (R' : P' ⥤ S) (R : P ⥤ S) (E : S ⥤ V) (H' : P' ⥤ V) (H : P ⥤ V)
    (coh' : H' ≅ R' ⋙ E) (coh : H ≅ R ⋙ E)
    (cor : (L ⋙ cs') ⋙ j'! ⋙ R' ≅ (L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R) (q : cs' ⋙ Fm ⟶ cs)
    (T : (L ⋙ cs) ⋙ j! ⋙ H ⟶ L) (T' : (L ⋙ cs') ⋙ j'! ⋙ H' ⟶ L) : Prop :=
  T' = Functor.whiskerLeft ((L ⋙ cs') ⋙ j'!) coh'.hom ≫ Functor.whiskerRight cor.hom E ≫
    Functor.whiskerLeft ((L ⋙ cs') ⋙ Fm ⋙ j!) coh.inv ≫
    Functor.whiskerRight (Functor.whiskerLeft L q) (j! ⋙ H) ≫ T

/-- `κ` is heterogeneously equal to `E` of the component of `cor` at `ν`. -/
def KcCornerHyp {V C' C P' P S : Type*} [Category V] [Category C'] [Category C] [Category P']
    [Category P] [Category S]
    (L : ℕ ⥤ V) (cs' : V ⥤ C') (j'! : C' ⥤ P') (Fm : C' ⥤ C) (j! : C ⥤ P)
    (R' : P' ⥤ S) (R : P ⥤ S) (E : S ⥤ V)
    (cor : (L ⋙ cs') ⋙ j'! ⋙ R' ≅ (L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R) (ν : ℕ)
    (κ : E.obj (((L ⋙ cs') ⋙ j'! ⋙ R').obj ν) ⟶ E.obj (((L ⋙ cs') ⋙ Fm ⋙ j! ⋙ R).obj ν)) : Prop :=
  HEq κ (E.map (cor.hom.app ν))

/-- The structure map `Spec A ⟶ Spec K` of a `K`-algebra `A`. -/
noncomputable def specAlgebraMap (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A] :
    AlgebraicGeometry.Spec (.of A) ⟶ AlgebraicGeometry.Spec (.of K) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K A))

end WeilConjectures.Etale


