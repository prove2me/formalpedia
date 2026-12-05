-- Prove2me | Definitions.hex_80.hex_7f.Def_WeilConjectures_Etale_LerayCompositionViaModelHeavy
-- name    : WeilConjectures_Etale_LerayCompositionViaModelHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:51:05.978774+00:00
-- url     : https://prove2.me/theorems/807f5d9b-93b3-5eac-aca6-31faad525d84
-- title:
--   The Leray composition isomorphism through a compactification graph
-- statement:
--   For models $(j,p)$ of $X\to S$, $(k,q)$ of $Y\to S$, $(i,r)$ of $X\to Y$ over a perfect field and a compactification graph $G$ (the closure of $X$ in $P\times_SQ$): `lerayCompositionViaModel` is the isomorphism $R(j,p)_!\cong R(k,q)_!\circ R(i,r)_!$ on a Leray level diagram, given an open immersion $v:X\to T\times_QY$ compatible with $G$; `lerayCompositionViaGraph` takes for $v$ the canonical lift.\n\n**Formalization Note.** This bundle holds only these isomorphisms; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.2.6, p. 193. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_10.Def_WeilConjectures_Etale_LerayThroughOpenIsoHeavy
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Definitions.hex_0c.hex_a4.Def_WeilConjectures_Etale_LerayCompositionViaModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Leray composition isomorphism through a compactification graph -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso lerayIndependentNatIso LerayCompactificationGraph)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The isomorphism `R(j, p)_! ≅ R(k, q)_! ∘ R(i, r)_!` on a Leray level diagram, through a compactification graph and an open immersion `v` into `T ×_Q Y`. -/
def lerayCompositionViaModel {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G : LerayCompactificationGraph w j p k q (i ≫ r))
    (v : X ⟶ pullback G.b k) [IsOpenImmersion v] (h₁ : v ≫ pullback.fst G.b k = G.u)
    (h₂ : v ≫ pullback.snd G.b k = i ≫ r) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q := by
  let s := pullback.snd G.b k
  let t := pullback.fst G.b k
  let wY := k ≫ (q ≫ w)
  have : LocallyOfFiniteType wY := inferInstanceAs (LocallyOfFiniteType (k ≫ (q ≫ w)))
  have : LocallyOfFiniteType (r ≫ wY) := inferInstance
  have : IsProper s := MorphismProperty.pullback_snd _ _ inferInstance
  have hs : LocallyProjective K s := by
    have e := locallyProjective_comp_closed (pullbackSymmetry G.b k).hom
      (locallyProjective_pullback_fst k G.b (q ≫ w) G.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  have : LocallyOfFiniteType (s ≫ wY) := inferInstance
  let e₁ := lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE
  let e₂ := lerayThroughOpenIso t s G.b G.rightProjective k
    (IsPullback.of_hasPullback G.b k) v q E hE
  let e₃ := lerayIndependentNatIso wY v s i r hs hr h₂ E hE
  have hu : E ⋙ lerayShriekAb (v ≫ t) (G.b ≫ q) = E ⋙ lerayShriekAb G.u (G.a ≫ p) := by
    rw [lerayShriekAb_congr' h₁, G.overBase]
  let A := lerayShriekAb k q
  exact e₁.symm ≪≫ (eqToIso hu).symm ≪≫ e₂ ≪≫
    (Functor.associator E (lerayShriekAb v s) A).symm ≪≫
    Functor.isoWhiskerRight e₃ A ≪≫ Functor.associator E (lerayShriekAb i r) A

/-- `lerayCompositionViaModel` with the canonical lift of the graph as `v`. -/
def lerayCompositionViaGraph {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] (hr : LocallyProjective K r)
    (G : LerayCompactificationGraph w j p k q (i ≫ r)) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q :=
  haveI := isOpenImmersion_graphLift G
  lerayCompositionViaModel w j p k q i r hr G (pullback.lift G.u (i ≫ r) G.right)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) E hE

end WeilConjectures.Etale


