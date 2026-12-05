-- Prove2me | Definitions.hex_bd.hex_31.Def_WeilConjectures_Etale_DominatedInnerIsoRestrDefs
-- name    : WeilConjectures_Etale_DominatedInnerIsoRestrDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:11:52.461619+00:00
-- url     : https://prove2.me/theorems/bd319e39-12ee-5c6e-9abb-b326cf410b3c
-- title:
--   Extension by zero along an open immersion preserves finite limits (local instance)
-- statement:
--   For an open immersion $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`sq1bShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_7a.Def_WeilConjectures_Etale_DominatedInnerIso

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
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance sq1bShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j


variable {K : Type} [Field K] [PerfectField K] {X P T : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
  (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end WeilConjectures.Etale


