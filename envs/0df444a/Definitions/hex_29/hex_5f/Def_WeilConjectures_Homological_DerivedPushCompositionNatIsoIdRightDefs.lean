-- Prove2me | Definitions.hex_29.hex_5f.Def_WeilConjectures_Homological_DerivedPushCompositionNatIsoIdRightDefs
-- name    : WeilConjectures_Homological_DerivedPushCompositionNatIsoIdRightDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:13:17.392488+00:00
-- url     : https://prove2.me/theorems/295fe5d1-9944-5246-8e56-0c88edeb67d8
-- title:
--   Identity functors and étale pushforward preserve injective objects (local instances)
-- statement:
--   - The identity functor of an abelian category $A$ sends injective objects to injective objects (`o3bc5gb1IdPresInjA`).
--   - For a morphism of schemes $f$ (universe $0$), the pushforward $f_*$ of abelian sheaves on the small étale sites sends injective sheaves to injective sheaves (`o3bc5gb1PreservesInjective`).
--   - The identity functor of abelian sheaves on the small étale site of a scheme $X$ (universe $0$) sends injective objects to injective objects (`o3bc5gb1IdPreservesInjective`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.2 (tag 0730): for a flat morphism of ringed topoi, $f_*$ sends injective modules to injective modules (here with constant coefficients $\mathbb Z$, where $f^{-1}$ is exact), p. 22. The statement on the identity functor is immediate. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Identity functors and étale pushforward preserve injective objects (local instances) -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale



open WeilConjectures.Homological


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

section Normalisation

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


section Composition

variable [EnoughInjectives A] [EnoughInjectives B]

local instance o3bc5gb1IdPresInjA : (𝟭 A).PreservesInjectiveObjects := ⟨fun hI ↦ hI⟩

end Composition

end Normalisation

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o3bc5gb1PreservesInjective {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (smallEtalePushforward f).PreservesInjectiveObjects :=
  ⟨fun {_} _ ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward f _⟩

local instance o3bc5gb1IdPreservesInjective (X : Scheme.{0}) :
    (𝟭 (SmallEtaleAbelianSheaf X)).PreservesInjectiveObjects := ⟨fun hI ↦ hI⟩

variable {X Y : Scheme.{0}}

end WeilConjectures.Etale


