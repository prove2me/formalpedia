-- Prove2me | Definitions.hex_5e.hex_37.Def_WeilConjectures_Etale_DominatedInnerIsoHeavy
-- name    : WeilConjectures_Etale_DominatedInnerIsoHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:16:27.860661+00:00
-- url     : https://prove2.me/theorems/5e37208b-84bc-5fcf-accc-e2ad4602db4a
-- title:
--   The inner comparison $Ra_*u_!\cong j_!$ along a dominating model
-- statement:
--   For a cartesian square $(u,1_X,a,j)$ with $u$, $j$ open immersions and $a$ proper locally projective over a perfect field, and a Leray level diagram $E$, `dominatedInnerIso` is the isomorphism $R(u,a)_!E\cong j_!^+E$, obtained from the open–proper exchange for the square.\n\n**Formalization Note.** This bundle holds only this isomorphism; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2.1, p. 196, and 5.1.7, p. 216. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy
import Definitions.hex_ae.hex_7a.Def_WeilConjectures_Etale_DominatedInnerIso

attribute [local instance] WeilConjectures.Etale.sq1bDefShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The inner comparison $Ra_*u_!\cong j_!$ along a dominating model -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram)
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `R(u, a)_! E ≅ j_! E` along a dominating model, from the open–proper exchange. -/
def dominatedInnerIso {K : Type} [Field K] [PerfectField K] {X P T : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb u a ≅ E ⋙ pullPlus (shriek j) := by
  let J := pullPlus (shriek j)
  let b := lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE
  have bu : E ⋙ lerayShriekAb ((𝟙 X) ≫ u) a = E ⋙ lerayShriekAb u a := by
    simp only [Category.id_comp]
  exact (eqToIso bu).symm ≪≫ b.symm ≪≫
    (Functor.associator E (lerayShriekAb (𝟙 X) (𝟙 X)) J).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft E (WeilConjectures.PoincareDuality.TraceFK.shriekPushId X) ≪≫
        Functor.rightUnitor E) J

end WeilConjectures.Etale


