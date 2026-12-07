-- Prove2me | Definitions.hex_0a.hex_87.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchangeHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T13:09:14.198151+00:00
-- url     : https://prove2.me/theorems/0a87141f-a29e-5efd-8079-b3af4117bd1a
-- title:
--   Compactly supported pushforward and open restriction
-- statement:
--   For $g$ proper and locally projective and an open pullback square, compactly supported pushforward through $X$ restricted to $V$ is compactly supported pushforward through $P$ (`lerayOpenExchangeNatIso`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1d.hex_5d.Thm_WeilConjectures_TraceFormula_Glue_RfShriekLambda_shriek_properPush_iso
import Definitions.hex_4d.hex_d8.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficientsHeavy
import Definitions.hex_2a.hex_05.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchange

attribute [local instance] WeilConjectures.PoincareDuality.FundSucc.LC.shriekFiniteLimitsLerayExchange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported pushforward and open restriction -/

open private WeilConjectures.PoincareDuality.FundSucc.LC.lerayOpenRestrict from Definitions.hex_2a.hex_05.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchange

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

namespace WeilConjectures.PoincareDuality.FundSucc.LC
open private lerayOpenRestrict from Definitions.hex_2a.hex_05.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchange

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

set_option backward.isDefEq.respectTransparency.types false in
private theorem lerayOpenSupport {K : Type} [Field K] [PerfectField K]
    {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective K g)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE : LerayLevelDiagram E) (x : D) :
    ∃ L, Nonempty (((E ⋙ lerayShriekAb (j ≫ jP) g).obj x) ≅
      (pullPlus (shriek jV)).obj L) := by
  obtain ⟨n, hn, L, ⟨a⟩⟩ := hE x
  letI : NeZero n := hn
  obtain ⟨b⟩ := forgetLerayShriek n (j ≫ jP) g L
  obtain ⟨c⟩ := WeilConjectures.TraceFormula.Glue.RfShriekLambda_shriek_properPush_iso n jP r g hg jV H j L
  let Vn := (RfShriekΛ n j r).obj L
  let G := exactDerivedPlusFunctor (forgetFunctor Y n)
  exact ⟨_, ⟨(lerayShriekAb (j ≫ jP) g).mapIso a ≪≫ b.symm ≪≫
    G.mapIso c.symm ≪≫ forgetLerayOpenShriekIso n jV Vn⟩⟩

set_option backward.isDefEq.respectTransparency.types false in

/-- Compactly supported pushforward commutes with restriction to an open of the base. -/
def lerayOpenExchangeNatIso {K : Type} [Field K] [PerfectField K]
    {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective K g)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE : LerayLevelDiagram E) :
    E ⋙ lerayShriekAb j r ⋙ pullPlus (shriek jV) ≅ E ⋙ lerayShriekAb (j ≫ jP) g := by
  let A := lerayShriekAb (j ≫ jP) g
  let R := pullPlus (restr jV)
  let S := pullPlus (shriek jV)
  exact Functor.isoWhiskerLeft E (Functor.isoWhiskerRight (lerayOpenRestrict jP r g jV H j).symm S ≪≫
    Functor.associator A R S) ≪≫
    (Functor.associator E A (R ⋙ S)).symm ≪≫
    openShriekCounitNatIso jV (E ⋙ A) (lerayOpenSupport jP r g hg jV H j E hE)

end WeilConjectures.PoincareDuality.FundSucc.LC


