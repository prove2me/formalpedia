-- Prove2me | Definitions.hex_05.hex_99.Def_WeilConjectures_Etale_NativeFiniteKappaHigherGlobalSectionDegDefs
-- name    : WeilConjectures_Etale_NativeFiniteKappaHigherGlobalSectionDegDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:13:57.805816+00:00
-- url     : https://prove2.me/theorems/05994b13-81d6-55ab-9b81-2e685389a760
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instance)
-- statement:
--   For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`preservesInjectivePushforwardNativeFiniteKappaGlobalSection`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it. The file keeps the heartbeat limit of its source module (`set_option maxHeartbeats 400000`), which here covers this declaration only.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_37.hex_53.Def_WeilConjectures_Etale_NativeFiniteGammaHigherGlobalSectionDegDefs
import Definitions.hex_8a.hex_3d.Def_WeilConjectures_Etale_NativeFiniteKappaHomologyActionDegDefs
import Definitions.hex_6b.hex_8e.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaGlobalSection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of étale abelian sheaves preserves injectives (local instance) -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (injective_pushforward)


open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance preservesInjectivePushforwardNativeFiniteKappaGlobalSection {P Q : Scheme.{0}} (p : P ⟶ Q) :
    (smallEtalePushforward p).PreservesInjectiveObjects := ⟨fun {_} hI => by
  let _ := hI
  exact injective_pushforward p _⟩

end WeilConjectures.Etale


