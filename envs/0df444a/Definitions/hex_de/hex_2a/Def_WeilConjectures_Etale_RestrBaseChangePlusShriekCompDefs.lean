-- Prove2me | Definitions.hex_de.hex_2a.Def_WeilConjectures_Etale_RestrBaseChangePlusShriekCompDefs
-- name    : WeilConjectures_Etale_RestrBaseChangePlusShriekCompDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:24:59.11123+00:00
-- url     : https://prove2.me/theorems/de2ab457-9e26-517e-9d8a-d86d0b2f1197
-- title:
--   Extension by zero along an étale morphism preserves finite limits (local instance)
-- statement:
--   For an étale morphism $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`o3bc5fhSolShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_95.hex_81.Def_WeilConjectures_Etale_RestrBaseChangeIso
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an étale morphism preserves finite limits (local instance) -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological





namespace WeilConjectures.Homological

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)

end WeilConjectures.Homological

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o3bc5fhSolShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

variable {U P X U' P' X' : Scheme.{0}} {j : U ⟶ P} [IsOpenImmersion j] {jP : P ⟶ X}
  [IsOpenImmersion jP] {j' : U' ⟶ P'} [IsOpenImmersion j'] {jP' : P' ⟶ X'} [IsOpenImmersion jP']
  {vU : U' ⟶ U} {vP : P' ⟶ P} {vX : X' ⟶ X}

end WeilConjectures.Etale


