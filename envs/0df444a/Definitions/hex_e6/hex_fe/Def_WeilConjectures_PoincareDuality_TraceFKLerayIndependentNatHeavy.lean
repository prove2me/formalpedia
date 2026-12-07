-- Prove2me | Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T14:21:52.422173+00:00
-- url     : https://prove2.me/theorems/e6fe02d6-8650-54c3-9c20-c89369f6133a
-- title:
--   Compactly supported pushforward is independent of the compactification
-- statement:
--   For two compactifications of $X$ over $S$ over a perfect field, the compactly supported pushforwards agree.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
import Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward is independent of the compactification -/

open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)


namespace WeilConjectures.PoincareDuality.TraceFK
open private graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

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

end WeilConjectures.PoincareDuality.TraceFK


