-- Prove2me | Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:58:30.261148+00:00
-- url     : https://prove2.me/theorems/c76fd091-c4aa-573c-b416-702f455e4f73
-- title:
--   Extension by zero recovers a complex vanishing on the closed part
-- statement:
--   If $M$ restricts to zero on the closed complement $Z$ of an open $V$, then $j_!j^*M\cong M$ (`iso_shriek_of_isZero_closed`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1f.hex_32.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforwardHeavy
import Definitions.hex_4e.hex_7b.Def_WeilConjectures_CurveTrace_TraceExcisionHeavy
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero recovers a complex vanishing on the closed part -/

noncomputable section
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

omit [NeZero n] in

theorem iso_shriek_of_isZero_closed {Z Y V : Scheme.{0}} (iZ : Z ⟶ Y) [IsClosedImmersion iZ]
    (jV : V ⟶ Y) [IsOpenImmersion jV] (hcompl : Set.range iZ.base = (Set.range jV.base)ᶜ)
    (M : DerivedCategory.Plus (Sheaves Y n)) (hM : IsZero ((pullbackPlus n iZ).obj M)) :
    Nonempty ((nativeDerivedShriekPlus jV n).obj ((pullbackPlus n jV).obj M) ≅ M) := by
  obtain ⟨m, hm⟩ := M.2
  have : M.obj.IsGE m := hm
  obtain ⟨G, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE M.obj m
  let eK : plusOf n G m ≅ M := DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.quotientCompQhIso (Sheaves Y n)).app G ≪≫ e.symm)
  have hS := excisionΛ_shortExact iZ jV hcompl n G
  have hT := DerivedCategory.triangleOfSES_distinguished hS
  have hG' : CochainComplex.IsStrictlyGE
      (((coefficientPullback n iZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj G) m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (coefficientPullback n iZ).map_isZero (G.isZero_of_isStrictlyGE m i hi)
  have z1 : IsZero (DerivedCategory.Q.obj
      (((coefficientPullback n iZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj G)) := by
    have h1 := hM.of_iso ((pullbackPlus n iZ).mapIso eK)
    have h2 := h1.of_iso (exactDerivedPlusOnComplexIso (coefficientPullback n iZ) ⟨G, m, inferInstance⟩).symm
    exact (DerivedCategory.Plus.ι.map_isZero h2).of_iso
      ((DerivedCategory.quotientCompQhIso (Sheaves Z n)).app _).symm
  have h3' : IsZero (DerivedCategory.Q.obj
      (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((coefficientPullback n iZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj G))) :=
    ((CoefficientFibre.coefficientPushforward n iZ).mapDerivedCategory.map_isZero z1).of_iso
      (((CoefficientFibre.coefficientPushforward n iZ).mapDerivedCategoryFactors.app
        (((coefficientPullback n iZ).mapHomologicalComplex (ComplexShape.up ℤ)).obj G)).symm)
  have h3 : IsZero (DerivedCategory.Q.obj (excisionΛ iZ jV hcompl n G).X₃) := h3'
  have hiso : IsIso (DerivedCategory.Q.map (excisionΛ iZ jV hcompl n G).f) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1 h3
  let c := exactDerivedPlusOnComplexIso (nativeShriek jV n)
    ((coefficientPullback n jV).mapCochainComplexPlus.obj ⟨G, m, inferInstance⟩)
  let total : DerivedCategory.Plus.ι.obj
      ((nativeDerivedShriekPlus jV n).obj ((pullbackPlus n jV).obj M)) ≅ M.obj :=
    DerivedCategory.Plus.ι.mapIso
      ((nativeDerivedShriekPlus jV n).mapIso ((pullbackPlus n jV).mapIso eK.symm) ≪≫
        (nativeDerivedShriekPlus jV n).mapIso
          (exactDerivedPlusOnComplexIso (coefficientPullback n jV) ⟨G, m, inferInstance⟩) ≪≫ c) ≪≫
      (DerivedCategory.quotientCompQhIso (Sheaves Y n)).app _ ≪≫
      @asIso _ _ _ _ (DerivedCategory.Q.map (excisionΛ iZ jV hcompl n G).f) hiso ≪≫ e.symm
  exact ⟨DerivedCategory.Plus.ι.preimageIso total⟩

end WeilConjectures.TraceFormula.Glue


