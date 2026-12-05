-- Prove2me | Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
-- name    : WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:05.821389+00:00
-- url     : https://prove2.me/theorems/7bda70a5-bad5-40b5-8a70-77869a2a64ce
-- title:
--   The map of mapped complexes given by a natural transformation, an isomorphism and a map of complexes
-- statement:
--   Let $S:\mathcal C\to\mathcal E$, $T:\mathcal C\to\mathcal D$, $R:\mathcal D\to\mathcal E$ be additive functors between preadditive categories, $\alpha:S\Rightarrow T\circ R$, $K$ a bounded-below cochain complex in $\mathcal C$, $L,H$ in $\mathcal D$, $e:T(K)\cong L$ and $b:L\to H$. `strictPullbackMap` is the composite map of bounded-below complexes $S(K)\to R(T(K))\to R(L)\to R(H)$ given by $\alpha$, $R(e)$ and $R(b)$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The map of mapped complexes given by a natural transformation, an isomorphism and a map of complexes -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  (S : C ⥤ E) (T : C ⥤ D) (R : D ⥤ E) [S.Additive] [T.Additive] [R.Additive]
  (α : S ⟶ T ⋙ R) (K : CochainComplex.Plus C) (L H : CochainComplex.Plus D)
  (e : T.mapCochainComplexPlus.obj K ≅ L) (b : L ⟶ H)

/-- The map `S(K) ⟶ R(H)` given by `α`, then `R(e)` and `R(b)`. -/
def strictPullbackMap : S.mapCochainComplexPlus.obj K ⟶ R.mapCochainComplexPlus.obj H :=
  ObjectProperty.homMk (X := S.mapCochainComplexPlus.obj K) (Y := R.mapCochainComplexPlus.obj H)
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K.obj ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R))
        (ComplexShape.up ℤ)).app K.obj).inv ≫
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).map e.hom.hom ≫
      (R.mapHomologicalComplex (ComplexShape.up ℤ)).map b.hom)

end WeilConjectures.CurveTrace


