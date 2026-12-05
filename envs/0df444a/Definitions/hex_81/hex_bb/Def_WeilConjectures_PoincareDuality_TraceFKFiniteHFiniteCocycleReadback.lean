-- Prove2me | Definitions.hex_81.hex_bb.Def_WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback
-- name    : WeilConjectures_PoincareDuality_TraceFKFiniteHFiniteCocycleReadback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:46.781732+00:00
-- url     : https://prove2.me/theorems/81bb6cbc-7598-519d-b2d3-2b60cf9eb6d7
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instance)
-- statement:
--   For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`preservesInjectivePushforwardFiniteHFiniteCocycleReadback`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_59.Def_WeilConjectures_CurveTrace_InjectiveFunctorResolution
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of étale abelian sheaves preserves injectives (local instance) -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (injective_pushforward)
namespace WeilConjectures.PoincareDuality.TraceFK

local instance preservesInjectivePushforwardFiniteHFiniteCocycleReadback {P Q : Scheme.{0}} (p : P ⟶ Q) :
    (smallEtalePushforward p).PreservesInjectiveObjects := ⟨fun {_} hI => by
  letI := hI
  exact injective_pushforward p _⟩

end WeilConjectures.PoincareDuality.TraceFK


