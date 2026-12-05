-- Prove2me | Definitions.hex_6b.hex_8e.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaGlobalSection
-- name    : WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaGlobalSection
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:06:38.673689+00:00
-- url     : https://prove2.me/theorems/6b8eb160-a8d0-52a1-9709-01068f2fa8b1
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instance)
-- statement:
--   For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`preservesInjectivePushforwardNativeFiniteGammaGlobalSection`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it. The file keeps the heartbeat limit of its source module (`set_option maxHeartbeats 400000`), which here covers this declaration only.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_bb.Def_WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback
import Definitions.hex_9d.hex_ee.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaCocycle
import Definitions.hex_7f.hex_eb.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineTraceMap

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



namespace WeilConjectures.PoincareDuality.TraceFK

universe u v w

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance preservesInjectivePushforwardNativeFiniteGammaGlobalSection {P Q : Scheme.{0}} (p : P ⟶ Q) :
    (smallEtalePushforward p).PreservesInjectiveObjects := ⟨fun {_} hI => by
  letI := hI
  exact injective_pushforward p _⟩

end WeilConjectures.PoincareDuality.TraceFK


