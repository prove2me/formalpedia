-- Prove2me | Definitions.hex_79.hex_28.Def_WeilConjectures_Homological_ResolutionPlusComparison
-- name    : WeilConjectures_Homological_ResolutionPlusComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:21.884374+00:00
-- url     : https://prove2.me/theorems/7928fa16-3933-5f0a-b5e1-fc0d8e447f8b
-- title:
--   A comparison of injective resolutions under an exact functor, in $C^+$
-- statement:
--   For an exact functor $F$, an injective resolution $R$ of $Y$, an injective resolution $R'$ of $F(Y)$ and a map of complexes $\psi:F(R)\to R'$, `resolutionPlusComparison` is the induced map $F(R)\to R'$ of bounded below complexes indexed by $\mathbb Z$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.20.2 (tag 05TI), p. 71 (right derived functors computed on injective resolutions). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKDerivedResolutionPlusNat
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A comparison of injective resolutions under an exact functor, in $C^+$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Proj (ψZ)
open WeilConjectures.PoincareDuality.TraceFK (resolutionPlus)

namespace WeilConjectures.Homological

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (F.obj Y))
  (ψ : (F.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

/-- The map `F(R) ⟶ R'` of bounded below complexes indexed by `ℤ` induced by `ψ`. -/
def resolutionPlusComparison :
    F.mapCochainComplexPlus.obj (resolutionPlus R) ⟶ resolutionPlus R' :=
  ObjectProperty.homMk (ψZ F R R' ψ)

end WeilConjectures.Homological


