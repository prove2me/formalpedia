-- Prove2me | Definitions.hex_e4.hex_e0.Def_WeilConjectures_TraceFormula_ProjBCHomology
-- name    : WeilConjectures_TraceFormula_ProjBCHomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:49.225032+00:00
-- url     : https://prove2.me/theorems/e4e06b47-5d0c-51d1-a04c-24bb0cb0c562
-- title:
--   The base change map on pushforwards of injective resolutions
-- statement:
--   For a commutative square with $f:Y\to X$, $g:X'\to X$, injective resolutions $R$ of $F$ and $R'$ of $g'^*F$ and a comparison $\psi$, `betaBC` is the map of complexes $g^*f_*R\to f'_*R'$; it is compatible with the identification of higher direct images with the homology of $f_*R$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change map on pushforwards of injective resolutions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi

section Square

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

/-- The base change map of complexes `g^* f_* R ⟶ f'_* R'`. -/
def betaBC : ((smallEtalePullback g).mapHomologicalComplex _).obj
      (((smallEtalePushforward f).mapHomologicalComplex _).obj R.cocomplex) ⟶
    ((smallEtalePushforward f').mapHomologicalComplex _).obj R'.cocomplex where
  f k := (bcMap h).app (R.cocomplex.X k) ≫ (smallEtalePushforward f').map (ψ.f k)
  comm' i j _ := by
    change ((bcMap h).app _ ≫ (smallEtalePushforward f').map (ψ.f i)) ≫
        (smallEtalePushforward f').map (R'.cocomplex.d i j) =
      (smallEtalePullback g).map ((smallEtalePushforward f).map (R.cocomplex.d i j)) ≫
        (bcMap h).app _ ≫ (smallEtalePushforward f').map (ψ.f j)
    have hψ := ψ.comm i j
    rw [Functor.mapHomologicalComplex_obj_d] at hψ
    rw [Category.assoc, ← Functor.map_comp, hψ, Functor.map_comp, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact ((bcMap h).naturality (R.cocomplex.d i j)).symm

lemma trFree_eq_pushP {U : SmallEtaleSite X} {A : SmallEtaleAbelianSheaf Y}
    (c : freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj U) ⟶ A) :
    trFree (smallEtaleSiteTopology X) (smallEtaleBaseChange f) U A c = pushP f U A c := rfl

lemma trFree_betaBC (U : SmallEtaleSite X) (n : ℕ)
    (c : freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj U) ⟶
      R.cocomplex.X n) :
    (pullbackFreeIso g U).inv ≫ (smallEtalePullback g).map
        (trFree (smallEtaleSiteTopology X) (smallEtaleBaseChange f) U _ c) ≫
        (betaBC h R R' ψ).f n =
      trFree (smallEtaleSiteTopology X') (smallEtaleBaseChange f') ((smallEtaleBaseChange g).obj U)
        _ (bcFree h U ≫ (smallEtalePullback g').map c ≫ ψ.f n) := by
  rw [← Category.assoc (bcFree h U), trFree_comp, trFree_eq_pushP, trFree_eq_pushP,
    ← homEquiv_pullbackFreeIso_hom, ← homEquiv_pullbackFreeIso_hom, bc_key h U c]
  simp only [betaBC, Category.assoc]
  rfl

omit h R R' ψ in

lemma isoHomology_apply (f : Y ⟶ X) (R : InjectiveResolution F) (n : ℕ)
    (V : (SmallEtaleSite X)ᵒᵖ) (y) :
    (higherDirectImageIsoHomology f R n).hom.hom.app V
        ((toHigherDirectImage f (n + 1) F).app V y) =
      (relHToHomology (smallEtaleSiteTopology X) (smallEtaleBaseChange f) R n).app V y := by
  have e := ((sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{u + 1}).homEquiv _
    _).apply_symm_apply (relHToHomology (smallEtaleSiteTopology X) (smallEtaleBaseChange f) R n)
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e V) y

omit R R' ψ in

lemma toPush_apply (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (V : X.Etale)
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj V)) G q) :
    (higherDirectImageToPush h q G).hom.app (op V) ((toHigherDirectImage f q G).app (op V) x) =
      (toHigherDirectImage f' q ((smallEtalePullback g').obj G)).app
        (op ((smallEtaleBaseChange g).obj V)) (relHBaseChange h q G V x) := by
  have e := ((sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{u + 1}).homEquiv
    (relHPre f q G) ((smallEtalePushforward g).obj
      ((higherDirectImage f' q).obj ((smallEtalePullback g').obj G)))).apply_symm_apply
    (relHBaseChangePre h q G ≫ Functor.whiskerLeft (smallEtaleBaseChange g).op
      (toSheafify (smallEtaleSiteTopology X') (relHPre f' q ((smallEtalePullback g').obj G))))
  rw [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op V)) x

variable (hψ : (smallEtalePullback g').map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

end Square

end WeilConjectures.TraceFormula.Proj


