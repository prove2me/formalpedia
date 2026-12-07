-- Prove2me | Definitions.hex_33.hex_5b.Def_WeilConjectures_Etale_LerayIndependentNatIsoBaseChangeDefsHeavy
-- name    : WeilConjectures_Etale_LerayIndependentNatIsoBaseChangeDefsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:51:19.036991+00:00
-- url     : https://prove2.me/theorems/335b7e5e-821a-5346-8018-5401ccf99b1e
-- title:
--   The change-of-model isomorphism through the compactification graph
-- statement:
--   For two locally projective models $(j,p)$, $(k,q)$ of the same map over a perfect field and a Leray level diagram $E$, the change-of-model isomorphism `lerayIndependentNatIso` is the inverse of the comparison along the dominating model given by the compactification graph (the closure of $X$ in $P\times_SQ$) for $(j,p)$, followed by the transport along the graph's factorization and the comparison along the graph for $(k,q)$.\n\n**Formalization Note.** This bundle holds only this unfolding lemma; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2.1, p. 196, 5.1.7, p. 216, and Lemma 5.2.3, p. 222; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.2.6, p. 193. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Definitions.hex_cf.hex_25.Def_WeilConjectures_Etale_LerayIndependentNatIsoBaseChangeDefs

attribute [local instance] WeilConjectures.Etale.bc5e7ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The change-of-model isomorphism through the compactification graph -/

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso lerayCompactificationGraph)

open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale derivedBaseChange_preservesInjective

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

/-- The change-of-model isomorphism is the inverse comparison along the graph for `(j, p)` followed by the comparison along the graph for `(k, q)`. -/
theorem lerayIndependentNatIso_eq (h₀ : j ≫ p = ((𝟙 X) ≫ k) ≫ q) :
    lerayIndependentNatIso w j p k q hp hq h E hE =
      (lerayDominatedNatIso j p (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).a (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).leftProjective (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).u (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).leftSquare E hE).symm ≪≫
        eqToIso (by rw [(lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).overBase] :
          E ⋙ lerayShriekAb (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).u ((lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).a ≫ p) = E ⋙ lerayShriekAb (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).u ((lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).b ≫ q)) ≪≫
        lerayDominatedNatIso k q (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).b (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).rightProjective (lerayCompactificationGraph w j p k q (𝟙 X) hp hq h₀).u
          (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h₀) E hE :=
  rfl

end WeilConjectures.Etale


