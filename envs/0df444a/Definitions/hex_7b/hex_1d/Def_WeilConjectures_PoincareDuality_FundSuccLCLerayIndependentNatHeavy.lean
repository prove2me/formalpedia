-- Prove2me | Definitions.hex_7b.hex_1d.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNatHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:51:14.726941+00:00
-- url     : https://prove2.me/theorems/7b1d8e46-862b-5017-8822-e3be6975ab3b
-- title:
--   Compactly supported pushforward is independent of the compactification
-- statement:
--   For two compactifications $X\subset P$ and $X\subset Q$ over $S$ over a perfect field, the compactly supported pushforwards agree (`lerayIndependentNatIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5f.hex_9e.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayDominatedNatHeavy
import Definitions.hex_2c.hex_07.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward is independent of the compactification -/

open private WeilConjectures.PoincareDuality.FundSucc.LC.graph_rightSquare_of_id from Definitions.hex_2c.hex_07.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)


namespace WeilConjectures.PoincareDuality.FundSucc.LC
open private graph_rightSquare_of_id from Definitions.hex_2c.hex_07.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNat

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported pushforwards through two compactifications are isomorphic. -/
def lerayIndependentNatIso {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb k q := by
  let h' : j ≫ p = ((𝟙 X) ≫ k) ≫ q := by simpa only [Category.id_comp] using h
  let G := lerayCompactificationGraph w j p k q (𝟙 X) hp hq h'
  let a := lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE
  let b := lerayDominatedNatIso k q G.b G.rightProjective G.u
    (graph_rightSquare_of_id w j p k q hp hq h') E hE
  have hG : E ⋙ lerayShriekAb G.u (G.a ≫ p) = E ⋙ lerayShriekAb G.u (G.b ≫ q) := by
    rw [G.overBase]
  exact a.symm ≪≫ eqToIso hG ≪≫ b

end WeilConjectures.PoincareDuality.FundSucc.LC


