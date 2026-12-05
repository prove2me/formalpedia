-- Prove2me | Definitions.hex_68.hex_79.Def_WeilConjectures_Etale_H0Pullback
-- name    : WeilConjectures_Etale_H0Pullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:58:34.702632+00:00
-- url     : https://prove2.me/theorems/6879aba4-c6cb-5c71-a7db-30c2a8f26e6d
-- title:
--   Pullback of locally constant functions along a morphism of schemes
-- statement:
--   Let $g:Y'\to Y$ be a morphism of schemes (universe $0$) and $A$ an abelian group. `LCpull g A` is the morphism from the sheaf of locally constant $A$-valued functions on $Y$ to the pushforward along $g$ of the corresponding sheaf on $Y'$, given on an étale $T\to Y$ by composing with the projection $T\times_YY'\to T$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_a0.hex_d2.Def_WeilConjectures_Etale_LocallyConstantFunctionsComplement
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of locally constant functions along a morphism of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.LocConstU

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (A : Ab.{1})

/-- Pullback of locally constant functions along `g`, as a morphism of étale sheaves. -/
def LCpull : LC (X := Y) A ⟶ (smallEtalePushforward g).obj (LC (X := Y') A) :=
  ObjectProperty.homMk
    { app T := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (pullback.fst T.unop.hom g).base.hom)
      naturality T T' f := by
        ext s
        refine LocallyConstant.ext fun x ↦ ?_
        let s' : LocallyConstant T.unop.left A := s
        change s' _ = s' _
        congr 1
        have hm : ((smallEtaleBaseChange g).map f.unop).left ≫ pullback.fst T.unop.hom g =
            pullback.fst T'.unop.hom g ≫ f.unop.left := by
          simp [smallEtaleBaseChange, MorphismProperty.Over.pullback, pullback.map]
        exact (congrArg (fun m ↦ m x) hm).symm }

end WeilConjectures.Etale.LocConstU


