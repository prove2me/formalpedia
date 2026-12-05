-- Prove2me | Definitions.hex_1b.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSheafTotal
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSheafTotal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:48:06.229382+00:00
-- url     : https://prove2.me/theorems/1b14e86d-b38e-507b-81cd-78000aa95418
-- title:
--   The total Godement resolution as a complex of $\mathbb Z/n$-module sheaves
-- statement:
--   The Godement double complex functor is additive (instance); its total complex of a complex killed by $n$ is killed by $n$ (`strictSheafTotal`); `nativeSheafTotal`, `nativeSheafTotalForgetIso`, `nativeSheafTotalMap`: the same as a complex of $\mathbb Z/n$-module sheaves, functorially.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total Godement resolution as a complex of $\mathbb Z/n$-module sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (n : ℕ)

/-- The Godement double complex functor is additive. Registered as an instance. -/
instance sheafBicomplexFunctor_additive : (sheafBicomplexFunctor X).Additive := by
  unfold sheafBicomplexFunctor
  infer_instance

theorem sheafTotalTermKilled (K : Category X n) (q : ℤ) :
    n • 𝟙 ((sheafTotalResolution X K.obj).X q) = 0 := by
  let B := (sheafBicomplexFunctor X).obj K.obj
  apply HomologicalComplex₂.total.hom_ext (K := B)
  intro i j hij
  have hk : n • 𝟙 ((B.X i).X j) = 0 :=
    TorsionActions.mapKilled (sheafBicomplexFunctor X ⋙
      HomologicalComplex.eval _ (.up ℤ) i ⋙ HomologicalComplex.eval _ (.up ℤ) j)
      n K.obj K.property
  calc
    B.ιTotal (.up ℤ) i j q hij ≫ (n • 𝟙 _) =
        (n • 𝟙 ((B.X i).X j)) ≫ B.ιTotal (.up ℤ) i j q hij := by simp
    _ = B.ιTotal (.up ℤ) i j q hij ≫ 0 := by rw [hk]; simp

/-- The total Godement resolution of an `n`-torsion complex. -/
def strictSheafTotal (K : Category X n) : Category X n :=
  ⟨sheafTotalResolution X K.obj, by
    apply HomologicalComplex.Hom.ext
    funext q
    exact sheafTotalTermKilled X n K q⟩

/-- The total Godement resolution as a complex of `ZMod n`-module sheaves. -/
def nativeSheafTotal (K : Category X n) : CochainComplex (Coefficients.Sheaves X n) ℤ :=
  Coefficients.liftComplex X n (strictSheafTotal X n K)

/-- The lifted total resolution recovers the abelian one. -/
def nativeSheafTotalForgetIso (K : Category X n) :
    ((Coefficients.forgetFunctor X n).mapHomologicalComplex (.up ℤ)).obj
      (nativeSheafTotal X n K) ≅ sheafTotalResolution X K.obj :=
  Coefficients.liftComplexForgetIso X n (strictSheafTotal X n K)

/-- The map of total Godement resolutions induced by a map of complexes. -/
def nativeSheafTotalMap {K L : Category X n} (f : K ⟶ L) :
    nativeSheafTotal X n K ⟶ nativeSheafTotal X n L :=
  ((Coefficients.forgetFunctor X n).mapHomologicalComplex (.up ℤ)).preimage
    ((nativeSheafTotalForgetIso X n K).hom ≫
      HomologicalComplex₂.total.map ((sheafBicomplexFunctor X).map f.hom) (.up ℤ) ≫
        (nativeSheafTotalForgetIso X n L).inv)

end WeilConjectures.CurveTrace.CoefficientComplex


