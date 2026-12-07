-- Prove2me | Definitions.hex_5f.hex_9e.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNatHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:16:37.230158+00:00
-- url     : https://prove2.me/theorems/5f9e7f98-dfa1-52d8-a3a2-c17dbe55e335
-- title:
--   Compactly supported pushforward through a dominating compactification
-- statement:
--   For a proper locally projective $a:T\to P$ dominating the compactification $X\subset P$, compactly supported pushforward computed through $T$ agrees with that through $P$ (`lerayDominatedNatIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0a.hex_87.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchangeHeavy
import Definitions.hex_a5.hex_45.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNat

attribute [local instance] WeilConjectures.PoincareDuality.FundSucc.LC.shriekFiniteLimitsLerayDom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward through a dominating compactification -/

open private WeilConjectures.PoincareDuality.FundSucc.LC.shriekPushId from Definitions.hex_a5.hex_45.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.FundSucc.LC
open private shriekPushId from Definitions.hex_a5.hex_45.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNat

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

end WeilConjectures.PoincareDuality.FundSucc.LC


