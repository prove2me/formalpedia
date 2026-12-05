-- Prove2me | Definitions.hex_5e.hex_85.Def_WeilConjectures_Etale_HigherShriekBaseChangeAppEqDerivedDefs
-- name    : WeilConjectures_Etale_HigherShriekBaseChangeAppEqDerivedDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:03:32.923495+00:00
-- url     : https://prove2.me/theorems/5e856476-dc82-5a09-8c4a-881f5ca3e8c9
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`derivedShriekBaseChange_preservesFiniteLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b3.hex_6e.Def_WeilConjectures_Etale_ExactLeftDerivedBaseChangeFacAppQuotientDefs
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_79.hex_28.Def_WeilConjectures_Homological_ResolutionPlusComparison
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory



namespace WeilConjectures.Homological

section Abstrait

variable {A B C C' D D' : Type*} [Category* A] [Category* B] [Category* C] [Category* C']
  [Category* D] [Category* D'] [Abelian A] [Abelian B] [Abelian C] [Abelian C'] [Abelian D]
  [Abelian D'] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [HasDerivedCategory C'] [HasDerivedCategory D] [HasDerivedCategory D']
  [EnoughInjectives C] [EnoughInjectives C']
  (J : A ⥤ C) (J' : B ⥤ C') (Uf : A ⥤ B) (I : C ⥤ C') (P : C ⥤ D) (P' : C' ⥤ D') (V : D ⥤ D')
  [J.Additive] [J'.Additive] [I.Additive] [P.Additive] [P'.Additive] [V.Additive]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  [PreservesFiniteLimits J'] [PreservesFiniteColimits J']
  [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

end Abstrait

end WeilConjectures.Homological

namespace WeilConjectures.Etale

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Homological


attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale derivedBaseChange_preservesInjective

local instance derivedShriekBaseChange_preservesFiniteLimits {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] : PreservesFiniteLimits (shriek j) :=
  RfShriek.preservesFiniteLimits_shriek j

variable {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

end WeilConjectures.Etale


