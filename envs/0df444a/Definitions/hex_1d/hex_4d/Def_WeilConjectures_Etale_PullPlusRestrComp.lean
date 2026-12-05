-- Prove2me | Definitions.hex_1d.hex_4d.Def_WeilConjectures_Etale_PullPlusRestrComp
-- name    : WeilConjectures_Etale_PullPlusRestrComp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:24:57.691575+00:00
-- url     : https://prove2.me/theorems/1d4df7f9-2dc7-5361-a17c-1e4a63316a25
-- title:
--   Composition of open restrictions on $D^+$, from sheaves
-- statement:
--   For open immersions $v:U\to P$, $t:P\to X$, `pullPlusRestrComp v t` is the isomorphism $(tv)^{*+}\cong v^{*+}t^{*+}$ on $D^+$ induced by $(tv)^*\cong v^*t^*$ on sheaves.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composition of open restrictions on $D^+$, from sheaves -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `(v ≫ t)^* ≅ t^* ⋙ v^*` on `D⁺`, induced by the composition isomorphism of restrictions on sheaves. -/
def pullPlusRestrComp {U P X : Scheme.{0}} (v : U ⟶ P) [IsOpenImmersion v] (t : P ⟶ X) [IsOpenImmersion t] :
    pullPlus (restr (v ≫ t)) ≅ pullPlus (restr t) ⋙ pullPlus (restr v) :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (derivedNatIso (restrCompIso v t) ≪≫ (derivedCompIso (restr t) (restr v)).symm))

end WeilConjectures.Etale


