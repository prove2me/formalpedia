-- Prove2me | Definitions.hex_f5.hex_e3.Def_WeilConjectures_Etale_ShriekHigherOHeavy
-- name    : WeilConjectures_Etale_ShriekHigherOHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:51:01.276718+00:00
-- url     : https://prove2.me/theorems/f5e3f96d-1e23-5e9a-b48b-799c90f63504
-- title:
--   Independence of the model for $R^n(\,\cdot\,)_!$ on sheaves
-- statement:
--   For two locally projective models $(j,p)$, $(k,q)$ of the same map over a perfect field and a diagram $G$ of sheaves whose single complexes form a Leray level diagram, `lerayIndependentO` is the change-of-model isomorphism $R(j,p)_!E\cong R(k,q)_!E$ on a Leray level diagram, declared with `irreducible_def`, and `lerayIndependentHigher` is the isomorphism $R^n(j,p)_!G\cong R^n(k,q)_!G$: $H^n$ of `lerayIndependentO`, through `shriekHigherO`.\n\n**Formalization Note.** This bundle holds only this isomorphism; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 3.3.2.1, p. 196, and 5.1.7, p. 216; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, Lemma 5.2.3, p. 222. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Definitions.hex_95.hex_9d.Def_WeilConjectures_Etale_ShriekHigherO

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Independence of the model for $R^n(\,\cdot\,)_!$ on sheaves -/

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayIndependentNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The change-of-model isomorphism `R(j, p)_! E ≅ R(k, q)_! E` on a Leray level diagram, declared irreducible (equal to `lerayIndependentNatIso`). -/
irreducible_def lerayIndependentO {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type} [Category D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb k q :=
  lerayIndependentNatIso w j p k q hp hq h E hE

set_option backward.isDefEq.respectTransparency.types false in

/-- The change-of-model isomorphism `R^n(j, p)_! G ≅ R^n(k, q)_! G` on a diagram of sheaves, read through `shriekHigherO`. -/
def lerayIndependentHigher {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D : Type} [Category D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0)) (n : ℕ) :
    G ⋙ RfShriek.higher j p n ≅ G ⋙ RfShriek.higher k q n :=
  Functor.isoWhiskerLeft G (shriekHigherO j p n).symm ≪≫
    Functor.isoWhiskerRight (lerayIndependentO w j p k q hp hq h
      (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0) hG)
      (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ)) ≪≫
    Functor.isoWhiskerLeft G (shriekHigherO k q n)

end WeilConjectures.Etale


