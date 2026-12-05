-- Prove2me | Definitions.hex_70.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBounds
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBounds
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:24.253314+00:00
-- url     : https://prove2.me/theorems/70f8d9e3-b048-5948-9758-1acf9a05706f
-- title:
--   Bounds for the Godement double complex
-- statement:
--   The Godement resolution of a sheaf lies in degrees $\ge0$ (instance); the Godement double complex of a complex $K$ in degrees $\ge a$ vanishes outside $i\ge a$, $j\ge0$, and its total complex lies in degrees $\ge a$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Bounds for the Godement double complex -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

/-- The Godement resolution lies in nonnegative degrees. Registered as an instance. -/
instance normalizedSheafFunctor_strictlyGE (F : SmallEtaleAbelianSheaf X) :
    ((normalizedSheafFunctor X).obj F).IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE (Godement.Normalized.extended X F) 0
  infer_instance

theorem sheafBicomplex_vanish (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ)
    (a : ℤ) [K.IsStrictlyGE a] (i j : ℤ) (h : i < a ∨ j < 0) :
    IsZero ((((sheafBicomplexFunctor X).obj K).X i).X j) := by
  rcases h with hi | hj
  · exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) j).map_isZero
      ((normalizedSheafFunctor X).map_isZero (K.isZero_of_isStrictlyGE a i hi))
  · exact ((normalizedSheafFunctor X).obj (K.X i)).isZero_of_isStrictlyGE 0 j hj

theorem sheafTotalResolution_strictlyGE (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ)
    (a : ℤ) [K.IsStrictlyGE a] : (sheafTotalResolution X K).IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext (K := (sheafBicomplexFunctor X).obj K)
  intro i j hij
  have hz : IsZero ((((sheafBicomplexFunctor X).obj K).X i).X j) :=
    sheafBicomplex_vanish X K a i j (by change i + j = q at hij; omega)
  exact hz.eq_of_src _ _

end WeilConjectures.CurveTrace.CoefficientComplex


