-- Prove2me | Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj
-- name    : WeilConjectures_Etale_RestrDerivedAdj
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:38:47.210303+00:00
-- url     : https://prove2.me/theorems/984d8757-9f04-5d00-99b9-960e40db3aef
-- title:
--   The derived adjunction $j^*\dashv Rj_*$ and the restriction base change map
-- statement:
--   For an étale $j$, `restrDerivedAdj j` is the adjunction $j^{*+}\dashv Rj_*$ on $D^+$ of étale sheaves. For a commutative square $g\circ j_P=j_V\circ r$ with $j_P$, $j_V$ étale, `restrBaseChange w` is the mate $j_V^*Rg_*\to Rr_*j_P^*$ of $Rg_*Rj_{P*}\cong Rj_{V*}Rr_*$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The derived adjunction $j^*\dashv Rj_*$ and the restriction base change map -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale derivedBaseChange_preservesInjective

/-- The adjunction `j^* ⊣ R j_*` on `D⁺` for an étale `j`. -/
def restrDerivedAdj {U X : Scheme.{0}} (j : U ⟶ X) [Etale j] :
    pullPlus (restr j) ⊣ (smallEtalePushforward j).rightDerivedFunctorPlus :=
  exactLeftDerivedRightAdjunction (restrAdj j)

/-- The base change map `j_V^* R g_* ⟶ R r_* j_P^*`, mate of the exchange of derived pushforwards. -/
def restrBaseChange {P X V Y : Scheme.{0}} {jP : P ⟶ X} [Etale jP] {r : P ⟶ V} {g : X ⟶ Y}
    {jV : V ⟶ Y} [Etale jV] (w : jP ≫ g = r ≫ jV) :
    (smallEtalePushforward g).rightDerivedFunctorPlus ⋙ pullPlus (restr jV) ⟶
      pullPlus (restr jP) ⋙ (smallEtalePushforward r).rightDerivedFunctorPlus :=
  (mateEquiv (restrDerivedAdj jP) (restrDerivedAdj jV)).symm (derivedPushExchange w).hom

end WeilConjectures.Etale


