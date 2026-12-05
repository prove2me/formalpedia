-- Prove2me | Definitions.hex_31.hex_10.Def_WeilConjectures_Etale_LerayThroughOpenIsoHeavy
-- name    : WeilConjectures_Etale_LerayThroughOpenIsoHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:16:17.762369+00:00
-- url     : https://prove2.me/theorems/31108cbc-9afc-5e2d-878e-7bf0a67dd796
-- title:
--   The Leray composition through an open subset
-- statement:
--   For a cartesian square $(t,s,b,k)$ with $t$, $k$ open immersions and $b$ proper locally projective over a perfect field, an open $v$ and $q$, `lerayThroughOpenIso` is the isomorphism $R(vt,bq)_!\cong R(k,q)_!\circ R(v,s)_!$ on a Leray level diagram: $R(bq)_*\cong Rq_*Rb_*$, then $Rq_*$ of the open–proper exchange $Rb_*(vt)_!\cong k_!Rs_*v_!$.\n\n**Formalization Note.** This bundle holds only this isomorphism; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5–5.1.6, pp. 215–216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy
import Definitions.hex_38.hex_67.Def_WeilConjectures_Etale_LerayThroughOpenIso

attribute [local instance] WeilConjectures.Etale.l2dShriekFiniteLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Leray composition through an open subset -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram derivedPushCompositionNatIso lerayOpenExchangeNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `R(v ≫ t, b ≫ q)_! ≅ R(k, q)_! ∘ R(v, s)_!` on a Leray level diagram, through the composition of derived pushforwards and the open–proper exchange. -/
def lerayThroughOpenIso {K : Type} [Field K] [PerfectField K]
    {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q)
    [IsOpenImmersion k] (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v]
    (q : Q ⟶ S) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb (v ≫ t) (b ≫ q) ≅ E ⋙ lerayShriekAb v s ⋙ lerayShriekAb k q := by
  let J := pullPlus (shriek (v ≫ t))
  let B := derivedPush b
  let F := derivedPush q
  let G := pullPlus (shriek k)
  let L := lerayShriekAb v s
  let c := lerayOpenExchangeNatIso t s b hb k H v E hE
  exact Functor.isoWhiskerLeft E (Functor.isoWhiskerLeft J (derivedPushCompositionNatIso b q) ≪≫
      (Functor.associator J B F).symm) ≪≫
    (Functor.associator E (J ⋙ B) F).symm ≪≫
    Functor.isoWhiskerRight (c.symm ≪≫ (Functor.associator E L G).symm) F ≪≫
    Functor.associator (E ⋙ L) G F ≪≫ Functor.associator E L (G ⋙ F)


end WeilConjectures.Etale


