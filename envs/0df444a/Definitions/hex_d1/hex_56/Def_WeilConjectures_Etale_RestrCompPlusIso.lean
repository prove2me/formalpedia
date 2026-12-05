-- Prove2me | Definitions.hex_d1.hex_56.Def_WeilConjectures_Etale_RestrCompPlusIso
-- name    : WeilConjectures_Etale_RestrCompPlusIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:54:05.125956+00:00
-- url     : https://prove2.me/theorems/d156427c-7774-570f-b100-20ea18e4c273
-- title:
--   Composition of étale restrictions on $D^+$, by conjugation
-- statement:
--   For étale $b:Y''\to Y'$ and $a:Y'\to Y$, `restrCompPlusIso b a` is the isomorphism $b^{*+}a^{*+}\cong(ab)^{*+}$ on $D^+$ conjugate (for the derived adjunctions $c^{*+}\dashv Rc_*$) to $R(ab)_*\cong Ra_*Rb_*$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3d.hex_e9.Def_WeilConjectures_Etale_DerivedBaseChangeFacAppDefs
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composition of étale restrictions on $D^+$, by conjugation -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological WeilConjectures.Etale.DerivedPushCocycle
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale derivedBaseChange_preservesInjective

/-- The isomorphism `b^* ∘ a^* ≅ (b ≫ a)^*` on `D⁺`, conjugate to the composition isomorphism of derived pushforwards. -/
def restrCompPlusIso {Y'' Y' Y : Scheme.{0}} (b : Y'' ⟶ Y') (a : Y' ⟶ Y) [Etale b] [Etale a] :
    pullPlus (restr a) ⋙ pullPlus (restr b) ≅ pullPlus (restr (b ≫ a)) :=
  (conjugateIsoEquiv (restrDerivedAdj (b ≫ a)) ((restrDerivedAdj a).comp (restrDerivedAdj b))).symm
    (derivedPushCompositionNatIso b a)

end WeilConjectures.Etale


