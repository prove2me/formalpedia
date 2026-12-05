-- Prove2me | Definitions.hex_cf.hex_25.Def_WeilConjectures_Etale_LerayIndependentNatIsoBaseChangeDefs
-- name    : WeilConjectures_Etale_LerayIndependentNatIsoBaseChangeDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:12:46.554947+00:00
-- url     : https://prove2.me/theorems/cf25e79d-5b1b-569f-92b9-4c828b626d60
-- title:
--   Extension by zero along an étale morphism preserves finite limits (local instance)
-- statement:
--   For an étale morphism $j$ of schemes (universe $0$), extension by zero $j_!$ (`shriek j`) on abelian sheaves of the small étale sites preserves finite limits (`bc5e7ShriekLimits`).
--
--   **Formalization Note.** A `local instance` is active only in its own file: files that need it reactivate it with `attribute [local instance]`. It is kept in a file of its own so that these files can import it.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $j_!$ is an exact functor, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
import Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero along an étale morphism preserves finite limits (local instance) -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale derivedBaseChange_preservesInjective

local instance bc5e7ShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [Etale j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

variable {K : Type} [Field K] [PerfectField K] {X P Q S X' P' Q' S' : Scheme.{0}}
  (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
  (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
  [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X]
  (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
  (w' : S' ⟶ Spec (.of K)) (j' : X' ⟶ P') [IsOpenImmersion j'] (p' : P' ⟶ S') [IsProper p']
  (k' : X' ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S') [IsProper q']
  [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')] [TopologicalSpace.NoetherianSpace X']
  (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (h' : j' ≫ p' = k' ≫ q')
  {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {v : S' ⟶ S}
  (hj : IsPullback vX j' j vP) (hk : IsPullback vX k' k vQ) (wP : vP ≫ p = p' ≫ v) (wQ : vQ ≫ q = q' ≫ v)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))

end WeilConjectures.Etale


