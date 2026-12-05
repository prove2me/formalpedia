-- Prove2me | Definitions.hex_ea.hex_a8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSingleColumn
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSingleColumn
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:05:11.023304+00:00
-- url     : https://prove2.me/theorems/eaa83b7d-db5d-5c4d-9c0d-5c3adfc30a79
-- title:
--   A complex is the total of its one-row double complex
-- statement:
--   `singleColumnZeroIso`, `singleColumnInclusion`, `singleColumnRetractionTerm`: the inclusion of $K$ into the total of its one-row double complex, an isomorphism in each degree (instance); `singleColumnTotalIso`: hence an isomorphism; `sheafTotalUnit`: $K\to$ its total Godement resolution, a quasi-isomorphism for $K$ bounded below.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_eb.hex_61.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A complex is the total of its one-row double complex -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ)

/-- The only nonzero entry of a one-row double complex. -/
abbrev singleColumnZeroIso (i : ℤ) :
    ((((singleColumnBicomplexFunctor X).obj K).X i).X 0) ≅ K.X i :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (K.X i)

/-- The inclusion of a complex into the total of its one-row double complex. -/
def singleColumnInclusion : K ⟶ ((singleColumnBicomplexFunctor X).obj K).total (.up ℤ) where
  f q := (singleColumnZeroIso X K q).inv ≫
    ((singleColumnBicomplexFunctor X).obj K).ιTotal (.up ℤ) q 0 q (by simp)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    let B := (singleColumnBicomplexFunctor X).obj K
    change ((singleColumnZeroIso X K i).inv ≫ B.ιTotal (.up ℤ) i 0 i _) ≫
      (B.D₁ (.up ℤ) i (i + 1) + B.D₂ (.up ℤ) i (i + 1)) = _
    rw [Category.assoc, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
      HomologicalComplex₂.ι_D₂]
    have hz : B.d₂ (.up ℤ) i 0 (i + 1) = 0 := by
      rw [B.d₂_eq (.up ℤ) i (i₂ := 0) (i₂' := 1) rfl (i + 1) (by simp)]
      have hd0 : (B.X i).d 0 1 = 0 :=
        HomologicalComplex.single_obj_d (.up ℤ) 0 (K.X i) 0 1
      rw [hd0, zero_comp, smul_zero]
    rw [hz, add_zero]
    rw [B.d₁_eq (.up ℤ) (i₁ := i) (i₁' := i + 1) (i₂ := 0) rfl
      (i₁₂ := i + 1) (by simp)]
    have hd : (B.d i (i + 1)).f 0 =
        (singleColumnZeroIso X K i).hom ≫ K.d i (i + 1) ≫
          (singleColumnZeroIso X K (i + 1)).inv :=
      HomologicalComplex.single_map_f_self (.up ℤ) 0 (K.d i (i + 1))
    have hs : ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (i, 0) = 1 := rfl
    rw [hs, one_smul, hd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl

/-- The inverse of that inclusion in one degree. -/
def singleColumnRetractionTerm (q : ℤ) :
    (((singleColumnBicomplexFunctor X).obj K).total (.up ℤ)).X q ⟶ K.X q :=
  ((singleColumnBicomplexFunctor X).obj K).totalDesc (fun i j hij => if hj : j = 0 then
    ((((singleColumnBicomplexFunctor X).obj K).X i).XIsoOfEq hj).hom ≫
      (singleColumnZeroIso X K i).hom ≫
        (K.XIsoOfEq (by subst j; change i + 0 = q at hij; omega)).hom else 0)

/-- The inclusion is an isomorphism in each degree. Registered as an instance. -/
instance singleColumnInclusion_term_isIso (q : ℤ) : IsIso ((singleColumnInclusion X K).f q) := by
  refine ⟨⟨singleColumnRetractionTerm X K q, ?_, ?_⟩⟩
  · change ((singleColumnZeroIso X K q).inv ≫
      ((singleColumnBicomplexFunctor X).obj K).ιTotal (.up ℤ) q 0 q _) ≫ _ = _
    simp only [Category.assoc, singleColumnRetractionTerm, HomologicalComplex₂.ι_totalDesc,
      dif_pos rfl, dif_pos True.intro, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Category.id_comp, Category.comp_id, Iso.inv_hom_id]
  · apply HomologicalComplex₂.total.hom_ext (K := (singleColumnBicomplexFunctor X).obj K)
    intro i j hij
    by_cases hj : j = 0
    · subst j
      have hi : i = q := by change i + 0 = q at hij; omega
      subst i
      simp only [singleColumnRetractionTerm, HomologicalComplex₂.ι_totalDesc_assoc,
        dif_pos rfl, dif_pos True.intro, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        Category.id_comp, Category.comp_id, singleColumnInclusion, Category.assoc,
        Iso.hom_inv_id_assoc]
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (K.X i) j hj).eq_of_src _ _

/-- A complex is isomorphic to the total of its one-row double complex. -/
def singleColumnTotalIso : K ≅ ((singleColumnBicomplexFunctor X).obj K).total (.up ℤ) := by
  letI := HomologicalComplex.Hom.isIso_of_components (singleColumnInclusion X K)
  exact asIso (singleColumnInclusion X K)

/-- The map from a complex to its total Godement resolution. -/
def sheafTotalUnit : K ⟶ sheafTotalResolution X K :=
  (singleColumnTotalIso X K).hom ≫ sheafTotalUnitOnSingles X K

theorem sheafTotalUnit_quasiIso (a : ℤ) [K.IsStrictlyGE a] : QuasiIso (sheafTotalUnit X K) := by
  letI := sheafTotalUnitOnSingles_quasiIso X K a
  unfold sheafTotalUnit
  infer_instance

end WeilConjectures.CurveTrace.CoefficientComplex


