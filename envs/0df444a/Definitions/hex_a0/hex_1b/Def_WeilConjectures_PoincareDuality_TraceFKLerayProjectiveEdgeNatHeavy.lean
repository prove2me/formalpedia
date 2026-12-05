-- Prove2me | Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T22:05:31.988203+00:00
-- url     : https://prove2.me/theorems/a01b2680-3b75-539e-b1ff-fd6836ea6545
-- title:
--   The edge map of compactly supported Leray
-- statement:
--   `lerayProjectiveEdgeNatIso`: the edge identification in top degree of the Leray composition for compactly supported pushforward.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Definitions.hex_81.hex_f0.Def_WeilConjectures_PoincareDuality_TraceFKLerayTopReadNatHeavy
import Definitions.hex_28.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNat

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayEdge

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The edge map of compactly supported Leray -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The top-degree edge identification of compactly supported Leray composition. -/
def lerayProjectiveEdgeNatIso {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    [hB : ∀ x, ((lerayShriekAb i r).obj (E.obj x)).IsLE (e : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i r).obj (E.obj x))) = 0) :
    let HS := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S)
      ((e : ℤ) + 2 * (d : ℤ))
    let H0 := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))
    let HY := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (e : ℤ)
    E ⋙ lerayShriekAb j p ⋙ HS ≅
      E ⋙ lerayShriekAb i r ⋙ HY ⋙ shriek k ⋙
        DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙ H0 := by
  let A := lerayShriekAb i r
  letI (x : D) : ((E ⋙ A).obj x).IsLE (e : ℤ) := hB x
  let B := lerayShriekAb k q
  let HS := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ))
  let c := lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE
  exact (Functor.associator E (lerayShriekAb j p) HS).symm ≪≫
    Functor.isoWhiskerRight c HS ≪≫
    Functor.isoWhiskerRight (Functor.associator E A B).symm HS ≪≫
    Functor.associator (E ⋙ A) B HS ≪≫
    lerayShriekTopReadNatIso k q hq d ℓ hd hℓ (E ⋙ A) e ht

end WeilConjectures.PoincareDuality.TraceFK


