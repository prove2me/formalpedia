-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.isZero_pullbackPlus_rightDerived_of_vanishOver
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:02:12.191171+00:00
-- url     : https://prove2.me/submissions/d74ef289-2dec-4133-999d-b227a6aeac8a

import Mathlib
import Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
import Theorems.hex_83.hex_b9.Thm_WeilConjectures_TraceFormula_Additivity_isZero_of_geomPt_fibers
import Theorems.hex_15.hex_b0.Thm_WeilConjectures_TraceFormula_Glue_GoodV_of_plus
import Theorems.hex_b4.hex_cd.Thm_WeilConjectures_TraceFormula_Glue_exists_forget_rightDerived_iso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Glue.isZero_pullbackPlus_rightDerived_of_vanishOver`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.sheafFiber_additive_RfV

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Lambda

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- Derived pushforward vanishes over a closed subset -/
theorem _root_.solution {k : Type} [Field k] [PerfectField k]
    {X Y Z : Scheme.{0}} (g : X ⟶ Y) (hg : LocallyProjective k g) (iZ : Z ⟶ Y)
    (M : DerivedCategory.Plus (Sheaves X n))
    (hM : ∀ i : ℤ, VanishOver g iZ ((forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (Sheaves X n) i).obj (DerivedCategory.Plus.ι.obj M)))) :
    IsZero ((pullbackPlus n iZ).obj ((CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj M)) := by
  obtain ⟨M', ⟨e1⟩, ⟨e2⟩⟩ := exists_forget_rightDerived_iso n g M
  have hGood : GoodV g iZ M' := by
    refine GoodV.of_plus (fun G hG ↦ GoodV.single_zero hg hG) M' fun i ↦ ?_
    exact VanishOver.of_iso ((mapDerivedCategoryHomologyIso (forgetFunctor X n) _ i).symm ≪≫
      ((DerivedCategory.homologyFunctor _ i).mapIso e1).symm) (hM i)
  let N := (pullbackPlus n iZ).obj ((CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj M)
  apply isZero_of_isZero_ι
  let f : DerivedCategory.Plus.ι.obj N ⟶ 0 := 0
  have hf : IsIso f := by
    rw [DerivedCategory.isIso_iff]
    intro q
    refine isIso_of_source_target_iso_zero _ ?_ (Functor.map_isZero _ (isZero_zero _)).isoZero
    refine IsZero.isoZero ?_
    refine IsZero.of_iso ?_ (pullbackPlusHomologyIso n iZ _ q)
    apply isZero_of_isZero_forget
    refine IsZero.of_iso ?_ ((coefficientPullbackForgetIso n iZ).app _)
    apply isZero_of_geomPt_fibers
    intro t
    refine IsZero.of_iso ?_ ((sheafFiberPullbackIso iZ (geomPt Z t)).app _).symm
    refine IsZero.of_iso (hGood q _ (geomPt Z t)) ?_
    exact ((Scheme.pointSmallEtale (geomPt Z t ≫ iZ)).sheafFiber (A := Ab.{1})).mapIso
      (mapDerivedCategoryHomologyIso (forgetFunctor Y n) _ q).symm ≪≫
      ((Scheme.pointSmallEtale (geomPt Z t ≫ iZ)).sheafFiber (A := Ab.{1})).mapIso
        ((DerivedCategory.homologyFunctor _ q).mapIso e2)
  exact IsZero.of_iso (isZero_zero _) (asIso f)

end Lambda

end WeilConjectures.TraceFormula.Glue
end

end
