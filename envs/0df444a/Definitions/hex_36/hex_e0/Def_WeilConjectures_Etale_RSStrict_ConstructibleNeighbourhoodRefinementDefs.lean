-- Prove2me | Definitions.hex_36.hex_e0.Def_WeilConjectures_Etale_RSStrict_ConstructibleNeighbourhoodRefinementDefs
-- name    : WeilConjectures_Etale_RSStrict_ConstructibleNeighbourhoodRefinementDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:40:54.552185+00:00
-- url     : https://prove2.me/theorems/36e0d855-b1ea-5c33-8c34-3cbaeddbaa85
-- title:
--   Affine étale neighbourhoods of a geometric point
-- statement:
--   Let $a:\operatorname{Spec}K\to X$ be a geometric point ($K$ separably closed), $j:U\to X$ étale with $U$ affine, and $b:\operatorname{Spec}K\to U$ with $j\circ b=a$. `affineNbhdOf a j b hb` is the corresponding affine étale neighbourhood of $a$ (an object of `ANbhd a`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and the preceding discussion of étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine étale neighbourhoods of a geometric point -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale.RSStrict

/-- The affine étale neighbourhood of a geometric point given by an étale map from an affine scheme with a point over it. -/
def affineNbhdOf {K : Type} [Field K] [IsSepClosed K] {X U : Scheme.{0}}
    (a : Spec (.of K) ⟶ X) (j : U ⟶ X) [Etale j] [IsAffine U]
    (b : Spec (.of K) ⟶ U) (hb : b ≫ j = a) : ANbhd a :=
  ⟨⟨Scheme.Etale.mk j, Over.homMk b hb⟩, (inferInstance : IsAffine U)⟩

end WeilConjectures.Etale.RSStrict


