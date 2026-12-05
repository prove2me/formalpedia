-- Prove2me | Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:54.119149+00:00
-- url     : https://prove2.me/theorems/292b86d4-6e70-5f9c-9f57-6aa132e92389
-- title:
--   Complexes of $\mathbb Z/n$-module sheaves and complexes killed by $n$
-- statement:
--   `toStrictComplex X n`: complexes of sheaves of $\mathbb Z/n$-modules to complexes of abelian sheaves killed by $n$; it is full, faithful and essentially surjective, hence an equivalence (instances), with `liftTerm`, `liftComplex`, `liftComplexForgetIso` giving the inverse.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Complexes of $\mathbb Z/n$-module sheaves and complexes killed by $n$ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (n : ℕ)

/-- Complexes of `ZMod n`-module sheaves as complexes of `n`-torsion abelian sheaves. -/
def toStrictComplex : CochainComplex (Sheaves X n) ℤ ⥤ CoefficientComplex.Category X n where
  obj K := ⟨((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).obj K, by
    apply HomologicalComplex.Hom.ext
    funext q
    exact forget_killed X n (K.X q)⟩
  map f := ObjectProperty.homMk
    (((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map f)
  map_id K := by
    apply ObjectProperty.hom_ext
    exact ((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map_id K
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact ((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map_comp f g

/-- The comparison of complexes is faithful. Registered as an instance. -/
instance strictComplex_faithful : (toStrictComplex X n).Faithful where
  map_injective h :=
    ((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map_injective
      (congrArg (fun a => a.hom) h)

/-- The comparison of complexes is full. Registered as an instance. -/
instance strictComplex_full : (toStrictComplex X n).Full where
  map_surjective f := by
    obtain ⟨a, ha⟩ := ((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective f.hom
    refine ⟨a, ?_⟩
    apply ObjectProperty.hom_ext
    exact ha

/-- A term of an `n`-torsion complex as a `ZMod n`-module sheaf. -/
def liftTerm (K : CoefficientComplex.Category X n) (q : ℤ) : Sheaves X n :=
  liftSheaf X n ⟨K.obj.X q,
    TorsionActions.mapKilled (HomologicalComplex.eval _ (ComplexShape.up ℤ) q) n K.obj K.property⟩

/-- An `n`-torsion complex as a complex of `ZMod n`-module sheaves. -/
def liftComplex (K : CoefficientComplex.Category X n) : CochainComplex (Sheaves X n) ℤ where
  X q := liftTerm X n K q
  d i j := (forgetFunctor X n).preimage (X := liftTerm X n K i) (Y := liftTerm X n K j) (K.obj.d i j)
  shape i j hij := by
    apply (forgetFunctor X n).map_injective
    rw [Functor.map_preimage, K.obj.shape i j hij, Functor.map_zero]
  d_comp_d' i j k _ _ := by
    apply (forgetFunctor X n).map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
      K.obj.d_comp_d i j k, Functor.map_zero]

/-- The lifted complex recovers the original complex. -/
def liftComplexForgetIso (K : CoefficientComplex.Category X n) :
    ((forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).obj (liftComplex X n K) ≅ K.obj :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j _
    change K.obj.d i j = (forgetFunctor X n).map
      ((forgetFunctor X n).preimage (X := liftTerm X n K i) (Y := liftTerm X n K j) (K.obj.d i j))
    exact ((forgetFunctor X n).map_preimage
      (X := liftTerm X n K i) (Y := liftTerm X n K j) (K.obj.d i j)).symm)

/-- The comparison of complexes is essentially surjective. Registered as an instance. -/
instance strictComplex_essSurj : (toStrictComplex X n).EssSurj where
  mem_essImage K := ⟨liftComplex X n K, ⟨ObjectProperty.isoMk _ (liftComplexForgetIso X n K)⟩⟩

/-- The comparison of complexes is an equivalence. Registered as an instance. -/
instance strictComplex_isEquivalence : (toStrictComplex X n).IsEquivalence where

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end WeilConjectures.CurveTrace.CoefficientComplex.Coefficients


