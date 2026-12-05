-- Prove2me | Definitions.hex_c7.hex_8e.Def_WeilConjectures_Etale_LerayDominatedNatIsoCocycleDefs
-- name    : WeilConjectures_Etale_LerayDominatedNatIsoCocycleDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:12:33.008824+00:00
-- url     : https://prove2.me/theorems/c78e57d6-7c3c-5ebe-92be-8425481fb3a7
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`sq1ShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_7a.Def_WeilConjectures_Etale_DominatedInnerIso
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an open immersion preserves finite limits (local instance) -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance sq1ShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


section Lectures

variable {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
  (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end Lectures

variable {K : Type} [Field K] [PerfectField K] {X P S T₁ T₃ : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
  (a₁ : T₁ ⟶ P) [IsProper a₁] (ha₁ : LocallyProjective K a₁)
  (u₁ : X ⟶ T₁) [IsOpenImmersion u₁] (H₁ : IsPullback u₁ (𝟙 X) a₁ j)
  (r : T₃ ⟶ T₁) [IsProper r] (hr : LocallyProjective K r)
  (u₃ : X ⟶ T₃) [IsOpenImmersion u₃] (H₃ : IsPullback u₃ (𝟙 X) r u₁)
  [IsProper (r ≫ a₁)] (hra : LocallyProjective K (r ≫ a₁)) (H₁₃ : IsPullback u₃ (𝟙 X) (r ≫ a₁) j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end WeilConjectures.Etale


