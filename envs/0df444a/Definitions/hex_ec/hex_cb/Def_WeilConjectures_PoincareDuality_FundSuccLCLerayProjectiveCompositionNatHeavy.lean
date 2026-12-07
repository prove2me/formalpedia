-- Prove2me | Definitions.hex_ec.hex_cb.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNatHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNatHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:59:03.617822+00:00
-- url     : https://prove2.me/theorems/eccb523f-9723-5bc0-bd29-44883f33e733
-- title:
--   Composition of compactly supported pushforwards
-- statement:
--   $R(g\circ f)_!\cong Rg_!Rf_!$ for compactified morphisms over a perfect field (`lerayProjectiveCompositionNatIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_1d.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayIndependentNatHeavy
import Definitions.hex_9d.hex_67.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNat

attribute [local instance] WeilConjectures.PoincareDuality.FundSucc.LC.shriekFiniteLimitsLerayCompNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composition of compactly supported pushforwards -/

open private WeilConjectures.PoincareDuality.FundSucc.LC.lerayShriekAb_congr from Definitions.hex_9d.hex_67.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)

namespace WeilConjectures.PoincareDuality.FundSucc.LC
open private lerayShriekAb_congr from Definitions.hex_9d.hex_67.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNat

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in
/-- Compactly supported pushforward through an open of a compactification. -/
private def lerayThroughOpenNatIso {K : Type} [Field K] [PerfectField K]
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

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported pushforward along a composite is the composite. -/
def lerayProjectiveCompositionNatIso {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q := by
  let G := lerayCompactificationGraph w j p k q (i ≫ r) hp hq h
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
  let model := G.exists_open_model
  let v := model.choose
  letI : IsOpenImmersion v := model.choose_spec.1
  have h₁ : v ≫ t = G.u := model.choose_spec.2.1
  have h₂ : v ≫ s = i ≫ r := model.choose_spec.2.2
  let e₁ := lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE
  let e₂ := lerayThroughOpenNatIso t s G.b G.rightProjective k
    (IsPullback.of_hasPullback G.b k) v q E hE
  let e₃ := lerayIndependentNatIso wY v s i r hs hr h₂ E hE
  have hu : E ⋙ lerayShriekAb (v ≫ t) (G.b ≫ q) = E ⋙ lerayShriekAb G.u (G.a ≫ p) := by
    rw [lerayShriekAb_congr h₁, G.overBase]
  let A := lerayShriekAb k q
  exact e₁.symm ≪≫ (eqToIso hu).symm ≪≫ e₂ ≪≫
    (Functor.associator E (lerayShriekAb v s) A).symm ≪≫
    Functor.isoWhiskerRight e₃ A ≪≫ Functor.associator E (lerayShriekAb i r) A

end WeilConjectures.PoincareDuality.FundSucc.LC


