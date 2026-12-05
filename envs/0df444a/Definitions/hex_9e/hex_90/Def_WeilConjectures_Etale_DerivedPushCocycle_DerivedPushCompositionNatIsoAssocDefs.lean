-- Prove2me | Definitions.hex_9e.hex_90.Def_WeilConjectures_Etale_DerivedPushCocycle_DerivedPushCompositionNatIsoAssocDefs
-- name    : WeilConjectures_Etale_DerivedPushCocycle_DerivedPushCompositionNatIsoAssocDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:33:49.627558+00:00
-- url     : https://prove2.me/theorems/9e9040a6-c021-5476-b9e8-dc35b1f5de5b
-- title:
--   Pushforward of étale abelian sheaves preserves injectives (local instances)
-- statement:
--   - For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`derivedPushCocycle_preservesInjective`).
--   - For morphisms $f:X\to Y$, $g:Y\to Z$ of schemes (universe $0$), the composite $g_*f_*$ of pushforwards of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`derivedPushCocycle_preservesInjective_comp`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e3.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of étale abelian sheaves preserves injectives (local instances) -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

section Schemes

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (injective_pushforward)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance derivedPushCocycle_preservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ injective_pushforward f _⟩

local instance derivedPushCocycle_preservesInjective_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y)
    (g : Y ⟶ Z) : (smallEtalePushforward f ⋙ smallEtalePushforward g).PreservesInjectiveObjects :=
  ⟨fun {_} hI ↦ (smallEtalePushforward g).injective_obj_of_injective
    ((smallEtalePushforward f).injective_obj_of_injective hI)⟩

end Schemes

end WeilConjectures.Etale.DerivedPushCocycle


