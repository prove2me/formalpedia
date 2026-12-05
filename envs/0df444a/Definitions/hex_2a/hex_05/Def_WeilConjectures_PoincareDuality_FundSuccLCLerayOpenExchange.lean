-- Prove2me | Definitions.hex_2a.hex_05.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchange
-- name    : WeilConjectures_PoincareDuality_FundSuccLCLerayOpenExchange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:13:57.69718+00:00
-- url     : https://prove2.me/theorems/2a050305-1d07-5c58-92f7-18c87f5fa521
-- title:
--   Diagrams of finite level
-- statement:
--   Here `pullPlus` is the functor induced on bounded-below derived categories by an exact functor. `LerayLevelDiagram E`: every object of $E$ comes from a $\mathbb Z/n$-complex; extension by zero composes (`pullPlusShriekComp`) and restricts along open pullback squares (`lerayOpenRestrict`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bc.hex_ac.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficients
import Definitions.hex_8e.hex_62.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenAdj
import Definitions.hex_8a.hex_bd.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayOpenNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Diagrams of finite level -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

namespace WeilConjectures.PoincareDuality.FundSucc.LC

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
local instance shriekFiniteLimitsLerayExchange {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

/-- Every object of the diagram comes from a complex of `ℤ/n`-sheaves. -/
def LerayLevelDiagram {D : Type*} [Category* D] {X : Scheme.{0}}
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) : Prop :=
  ∀ x, ∃ (n : ℕ) (_ : NeZero n) (L : DerivedCategory.Plus (Sheaves X n)),
    Nonempty (E.obj x ≅ (exactDerivedPlusFunctor (forgetFunctor X n)).obj L)

set_option backward.isDefEq.respectTransparency.types false in
/-- Extension by zero along a composite of open immersions. -/
private def pullPlusShriekComp {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ X) [IsOpenImmersion k] :
    pullPlus (shriek (j ≫ k)) ≅ pullPlus (shriek j) ⋙ pullPlus (shriek k) :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (derivedNatIso (shriekCompIso j k) ≪≫ (derivedCompIso (shriek j) (shriek k)).symm))

set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction of compactly supported pushforward along an open pullback square. -/
private def lerayOpenRestrict {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] :
    lerayShriekAb (j ≫ jP) g ⋙ pullPlus (restr jV) ≅ lerayShriekAb j r := by
  let L := pullPlus (shriek j)
  let M := pullPlus (shriek jP)
  let R := pullPlus (restr jP)
  let F := derivedPush r
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedPushOpenBaseChangeNatIso jP r g jV H) ≪≫
    Functor.isoWhiskerRight (pullPlusShriekComp j jP) (R ⋙ F) ≪≫
    Functor.associator L M (R ⋙ F) ≪≫
    Functor.isoWhiskerLeft L ((Functor.associator M R F).symm ≪≫
      Functor.isoWhiskerRight (openShriekUnitNatIso jP).symm F ≪≫ Functor.leftUnitor F)

end WeilConjectures.PoincareDuality.FundSucc.LC


