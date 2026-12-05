-- Prove2me | Definitions.hex_5c.hex_65.Def_WeilConjectures_Homological_PostExactUnit
-- name    : WeilConjectures_Homological_PostExactUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:09:50.717173+00:00
-- url     : https://prove2.me/theorems/5c656310-c76a-549a-80f8-68556fc8c62c
-- title:
--   The comparison $R(L\circ P)\to L^+\circ RP$ for an exact $L$
-- statement:
--   For an additive $P$ and an exact $L$: `postExactUnit P L` is the natural map from $K^+(LP)$ followed by the localization to $L^+\circ RP$ composed with the localization, built from the derived unit of $P$; `postExactComparison P L` is the induced map $R(LP)\to L^+\circ RP$ given by the universal property of $R(LP)$ as a left Kan extension.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (2.2.6) and (2.2.6.1), p. 45 ($G\circ RF$ is a right derived functor of $GF$ when $G$ is exact), and (2.1.1), pp. 38–39. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison $R(L\circ P)\to L^+\circ RP$ for an exact $L$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors)

namespace WeilConjectures.Homological

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

/-- The natural map `Q ∘ K⁺(P ⋙ L) ⟶ L⁺ ∘ RP ∘ Q` built from the derived unit of `P`. -/
def postExactUnit : (P ⋙ L).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
    DerivedCategory.Plus.Qh ⋙ (P.rightDerivedFunctorPlus ⋙ pullPlus L) :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L))).inv
      DerivedCategory.Plus.Qh ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft P.mapHomotopyCategoryPlus (pullFactors L).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight P.rightDerivedFunctorPlusUnit (pullPlus L) ≫ (Functor.associator _ _ _).hom

/-- The comparison `R(P ⋙ L) ⟶ RP ⋙ L⁺`, by the universal property of the right derived functor. -/
def postExactComparison : (P ⋙ L).rightDerivedFunctorPlus ⟶ P.rightDerivedFunctorPlus ⋙ pullPlus L :=
  (P ⋙ L).rightDerivedFunctorPlus.descOfIsLeftKanExtension (P ⋙ L).rightDerivedFunctorPlusUnit _
    (postExactUnit P L)

end WeilConjectures.Homological


