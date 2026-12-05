-- Prove2me | Definitions.hex_9d.hex_ee.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaCocycle
-- name    : WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaCocycle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:56:34.429794+00:00
-- url     : https://prove2.me/theorems/9dee69d3-7be6-5d99-8cdb-8bcf7a6d4cea
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instance)
-- statement:
--   For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`preservesInjectivePushforwardNativeFiniteGammaCocycle`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it. The file keeps the heartbeat limit of its source module (`set_option maxHeartbeats 400000`), which here covers this declaration only.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_1d.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaHomology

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
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local instance preservesInjectivePushforwardNativeFiniteGammaCocycle {P Q : Scheme.{0}} (p : P ⟶ Q) :
    (smallEtalePushforward p).PreservesInjectiveObjects := ⟨fun {_} hI => by
  letI := hI
  exact injective_pushforward p _⟩

end WeilConjectures.PoincareDuality.TraceFK


