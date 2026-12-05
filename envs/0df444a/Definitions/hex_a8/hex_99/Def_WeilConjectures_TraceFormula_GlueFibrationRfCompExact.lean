-- Prove2me | Definitions.hex_a8.hex_99.Def_WeilConjectures_TraceFormula_GlueFibrationRfCompExact
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfCompExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:34:39.024506+00:00
-- url     : https://prove2.me/theorems/a89991ff-58a9-5ce1-927d-828b6b18e0b6
-- title:
--   Derived functor of a composite with an exact functor
-- statement:
--   `rightDerivedPlusCompExactIso`: for $H\cong G\circ F$ with $G$ exact, $RH(M)\cong G(RF(M))$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_eb.Def_WeilConjectures_TraceFormula_GlueCtfLineDevissage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived functor of a composite with an exact functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section Comp

variable {Y Y' Y'' : Scheme.{0}} (F : Sheaves Y n ⥤ Sheaves Y' n) [F.Additive]
  (G : Sheaves Y' n ⥤ Sheaves Y'' n) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (Hc : Sheaves Y n ⥤ Sheaves Y'' n) [Hc.Additive] (α : F ⋙ G ≅ Hc)

/-- `R(G ∘ F)(M) ≅ G(RF(M))` for `G` exact. -/
def rightDerivedPlusCompExactIso (M : DerivedCategory.Plus (Sheaves Y n)) :
    DerivedCategory.Plus.ι.obj (Hc.rightDerivedFunctorPlus.obj M) ≅
      G.mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj M)) :=
  let a := M.2.choose
  have : M.IsGE a := (M.isGE_ι_obj_iff a).1 M.2.choose_spec
  let L := (DerivedCategory.Plus.exists_injective_nonempty_iso M a).choose
  let eM : DerivedCategory.Plus.Q.obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≅ M :=
    (DerivedCategory.Plus.exists_injective_nonempty_iso M a).choose_spec.choose_spec.some
  let X := (HomotopyCategory.Plus.quotient _).obj ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  DerivedCategory.Plus.ι.mapIso (Hc.rightDerivedFunctorPlus.mapIso eM.symm) ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso (Hc.rightDerivedFunctorPlusUnit.app X)).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (DerivedCategory.Plus.Qh.mapIso
      ((Functor.mapHomotopyCategoryPlusCompIso α).app X).symm) ≪≫
    (G.mapDerivedCategoryFactorsh.app
      ((HomotopyCategory.Plus.ι _).obj (F.mapHomotopyCategoryPlus.obj X))).symm ≪≫
    G.mapDerivedCategory.mapIso (DerivedCategory.Plus.ι.mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app X))) ≪≫
    G.mapDerivedCategory.mapIso (DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso eM))

end Comp

end WeilConjectures.TraceFormula.Glue


