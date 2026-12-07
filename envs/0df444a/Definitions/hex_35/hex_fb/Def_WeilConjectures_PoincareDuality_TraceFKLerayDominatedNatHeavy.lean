-- Prove2me | Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:16:29.168346+00:00
-- url     : https://prove2.me/theorems/35fb5293-2e3f-51c1-a80d-7214cd9e9968
-- title:
--   Compactly supported pushforward through a dominating compactification
-- statement:
--   Compactly supported pushforward computed through a proper locally projective $T\to P$ dominating $X\subset P$ agrees with that through $P$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayDom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward through a dominating compactification -/

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.TraceFK
open private shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported pushforward through a dominating compactification agrees with the original one. -/
def lerayDominatedNatIso {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb u (a ≫ p) ≅ E ⋙ lerayShriekAb j p := by
  let F := derivedPush p
  let U := pullPlus (shriek u)
  let J := pullPlus (shriek j)
  let b := lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE
  have bu : E ⋙ lerayShriekAb ((𝟙 X) ≫ u) a = E ⋙ lerayShriekAb u a := by
    simp only [Category.id_comp]
  let c := (eqToIso bu).symm ≪≫ b.symm ≪≫
    (Functor.associator E (lerayShriekAb (𝟙 X) (𝟙 X)) J).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft E (shriekPushId X) ≪≫ Functor.rightUnitor E) J
  exact Functor.isoWhiskerLeft E (Functor.isoWhiskerLeft U (derivedPushCompositionNatIso a p) ≪≫
      (Functor.associator U (derivedPush a) F).symm) ≪≫
    (Functor.associator E (lerayShriekAb u a) F).symm ≪≫
    Functor.isoWhiskerRight c F ≪≫ Functor.associator E J F

end WeilConjectures.PoincareDuality.TraceFK


