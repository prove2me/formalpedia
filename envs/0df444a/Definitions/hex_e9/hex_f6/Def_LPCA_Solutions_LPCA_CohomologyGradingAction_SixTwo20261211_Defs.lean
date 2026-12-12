-- Prove2me | Definitions.hex_e9.hex_f6.Def_LPCA_Solutions_LPCA_CohomologyGradingAction_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_CohomologyGradingAction_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:57:07.034848+00:00
-- url     : https://prove2.me/theorems/e9f6c273-978f-514e-8b19-a34d8b2321bc
-- title:
--   Cohomology Grading Action — Theorem 2.5 and 6.2 development
-- statement:
--   Selected constructions and results for cohomology grading action, part of the development underlying the vertex-prime (Theorem 2.5) and coordinate-prime (Theorem 6.2) structure theorems. Of its declarations, the headline proofs use ambientCechHomologyFieldIso_variable, ambientVariableCochainMap_homology, ambientVariableCochainMap_sc, supportCohomologyDirectSumIso_ι_inv_variable, supportCohomologyFieldCechIso_inv_variable, supportCohomologyFieldCechIso_variable, supportCohomologyVariableEnd; the others (ambientCechHomologyFieldIso_variable_assoc, supportCohomologyFieldCechIso_inv_variable_assoc, supportCohomologyFieldCechIso_variable_assoc) are supplementary and are not used in the proofs of the two headline theorems. The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   On each homogeneous cohomology summand of degree a, the direct-sum comparison intertwines multiplication by x_j on the original Ext-colimit object with the degree-shift map localizedCechCohomologyVariableMap from degree a to a + e_j.
--
--   Multiplication by x_j on the original Ext-colimit object, regarded as a k-linear endomorphism by restriction of scalars.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_CohomologyGradingAction.lean, selected declarations in lines 18–129; source SHA-256 2fb9007312b0a6dd1e0f29d5980acbccd6e4833d54ce5fd2045bed832e61344e; exact-source certificate Sapelo2 job 50985839.

import Mathlib
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Definitions.hex_3d.hex_dd.Def_LPCA
import Definitions.hex_14.hex_fb.Def_LPCA_Proofs_BassLyubeznik_SignedCore_Common_Defs
import Definitions.hex_8c.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_dd_sum_Defs
import Definitions.hex_40.hex_e0.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_insert_Defs
import Definitions.hex_cb.hex_d3.Def_LPCA_Proofs_BassLyubeznik_SignedCore_eps_mul_self_Defs
import Definitions.hex_bd.hex_d2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_exists_insert_of_inc_ne_zero_Defs
import Definitions.hex_97.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_hc_inc_sum_Defs
import Definitions.hex_60.hex_23.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_eq_zero_Defs
import Definitions.hex_90.hex_fe.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_inc_sum_Defs
import Definitions.hex_86.hex_e4.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_insert_Defs
import Definitions.hex_a5.hex_50.Def_LPCA_Proofs_BassLyubeznik_SignedCore_inc_sdiff_Defs
import Definitions.hex_62.hex_49.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_erase_self_Defs
import Definitions.hex_3e.hex_4c.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_gt_Defs
import Definitions.hex_3c.hex_a2.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_insert_of_lt_Defs
import Definitions.hex_68.hex_73.Def_LPCA_Proofs_BassLyubeznik_SignedCore_nu_sdiff_add_Defs
import Definitions.hex_01.hex_e3.Def_LPCA_Solutions_LPCA_AmbientCechComplex_Defs
import Definitions.hex_aa.hex_92.Def_LPCA_Solutions_LPCA_AmbientFieldScalars_Defs
import Definitions.hex_2d.hex_bc.Def_LPCA_Solutions_LPCA_AmbientLocalizationTelescope_Defs
import Definitions.hex_2b.hex_d8.Def_LPCA_Solutions_LPCA_AmbientLocalizations_Defs
import Definitions.hex_19.hex_9f.Def_LPCA_Solutions_LPCA_CechComplex_Defs
import Definitions.hex_0e.hex_17.Def_LPCA_Solutions_LPCA_CechComplex_MinusOne20261025_Defs
import Definitions.hex_a0.hex_ae.Def_LPCA_Solutions_LPCA_CechComplex_SixTwo20261211_Defs
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_ce.hex_0c.Def_LPCA_Solutions_LPCA_CechDifferential_MinusOne20261025_Defs
import Definitions.hex_36.hex_8c.Def_LPCA_Solutions_LPCA_CechGradedInclusions_Defs
import Definitions.hex_9e.hex_1a.Def_LPCA_Solutions_LPCA_CechGradingAction_SixOne20261024_Defs
import Definitions.hex_3f.hex_17.Def_LPCA_Solutions_LPCA_CechGradingAction_SixTwo20261211_Defs
import Definitions.hex_9e.hex_3c.Def_LPCA_Solutions_LPCA_CechGradingColimit_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_5e.hex_9b.Def_LPCA_Solutions_LPCA_CechSquareZero_Defs
import Definitions.hex_c2.hex_45.Def_LPCA_Solutions_LPCA_CechTermGrading_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_0a.hex_cd.Def_LPCA_Solutions_LPCA_CechTerms_MinusOne20261025_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_bd.hex_fd.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixOne20261024_Defs
import Definitions.hex_e2.hex_9f.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixTwo20261211_Defs
import Definitions.hex_71.hex_56.Def_LPCA_Solutions_LPCA_CechVariableNaturality_Defs
import Definitions.hex_bc.hex_ae.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixOne20261024_Defs
import Definitions.hex_0f.hex_74.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixTwo20261211_Defs
import Definitions.hex_cc.hex_08.Def_LPCA_Solutions_LPCA_CohomologyGradingAction_SixOne20261024_Defs
import Definitions.hex_8f.hex_65.Def_LPCA_Solutions_LPCA_CohomologyGradingInclusions_Defs
import Definitions.hex_0f.hex_84.Def_LPCA_Solutions_LPCA_CoordinateKoszulAugmentation_Defs
import Definitions.hex_dd.hex_d1.Def_LPCA_Solutions_LPCA_CoordinateKoszulExt_Defs
import Definitions.hex_2a.hex_9b.Def_LPCA_Solutions_LPCA_CoordinateKoszulHom_Defs
import Definitions.hex_f3.hex_5a.Def_LPCA_Solutions_LPCA_CoordinateKoszulResolution_Defs
import Definitions.hex_d7.hex_59.Def_LPCA_Solutions_LPCA_CoordinateKoszulTransitions_Defs
import Definitions.hex_df.hex_07.Def_LPCA_Solutions_LPCA_CoordinateKoszul_Defs
import Definitions.hex_51.hex_e6.Def_LPCA_Solutions_LPCA_CoordinatePowerCofinality_Defs
import Definitions.hex_0a.hex_04.Def_LPCA_Solutions_LPCA_ExactColimitHomologyLegs_Defs
import Definitions.hex_03.hex_71.Def_LPCA_Solutions_LPCA_ExactColimitHomology_Defs
import Definitions.hex_be.hex_94.Def_LPCA_Solutions_LPCA_FilteredColimitHomology_Defs
import Definitions.hex_5d.hex_b4.Def_LPCA_Solutions_LPCA_FinitePiColimit_Defs
import Definitions.hex_bb.hex_ac.Def_LPCA_Solutions_LPCA_FinitePiGrading_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_0f.hex_a5.Def_LPCA_Solutions_LPCA_HomLocalizationColumns_Defs
import Definitions.hex_5f.hex_16.Def_LPCA_Solutions_LPCA_HomLocalizationDifferential_Defs
import Definitions.hex_01.hex_cc.Def_LPCA_Solutions_LPCA_KoszulAugmentationNaturality_Defs
import Definitions.hex_c2.hex_ba.Def_LPCA_Solutions_LPCA_KoszulExactness_Defs
import Definitions.hex_3e.hex_af.Def_LPCA_Solutions_LPCA_KoszulGrading_Defs
import Definitions.hex_37.hex_c1.Def_LPCA_Solutions_LPCA_KoszulHomDiagram_Defs
import Definitions.hex_76.hex_ea.Def_LPCA_Solutions_LPCA_KoszulHomTransitions_Defs
import Definitions.hex_a4.hex_d7.Def_LPCA_Solutions_LPCA_KoszulMultidegree_Defs
import Definitions.hex_93.hex_b6.Def_LPCA_Solutions_LPCA_LaurentFaceEvaluation_Defs
import Definitions.hex_2d.hex_d0.Def_LPCA_Solutions_LPCA_LegacyExtNaturality_Defs
import Definitions.hex_d1.hex_f2.Def_LPCA_Solutions_LPCA_LocalCohomologyCechComparison_Defs
import Definitions.hex_40.hex_82.Def_LPCA_Solutions_LPCA_LocalCohomologyGrading_Defs
import Definitions.hex_40.hex_48.Def_LPCA_Solutions_LPCA_LocalCohomologyKoszulComparison_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_a0.hex_1d.Def_LPCA_Solutions_LPCA_LocalizationTelescope_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_74.hex_50.Def_LPCA_Solutions_LPCA_LocalizedDegreeSeparation_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_c0.hex_48.Def_LPCA_Solutions_LPCA_LocalizedGradingSpan_Defs
import Definitions.hex_8d.hex_bc.Def_LPCA_Solutions_LPCA_LocalizedGrading_Defs
import Definitions.hex_64.hex_fe.Def_LPCA_Solutions_LPCA_ModuleDirectSumColimit_Defs
import Definitions.hex_f1.hex_6b.Def_LPCA_Solutions_LPCA_SignedSubsetMatrices_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_30.hex_fa.Def_LPCA_Solutions_LPCA_SimplexDegreeContraction_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem ambientVariableCochainMap_sc (rank : V ↪ ℕ) (K : Complex V)
    (T : Finset V) (j : V) (q : ℕ) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} (MvPolynomial V k))
      (ComplexShape.up ℕ) q).map (ambientVariableCochainMap k rank K T j) =
        (MvPolynomial.X j : MvPolynomial V k) •
          𝟙 ((ambientCechComplex k rank K T).sc q) := by
  ext <;> rfl

theorem ambientVariableCochainMap_homology (rank : V ↪ ℕ) (K : Complex V)
    (T : Finset V) (j : V) (q : ℕ) :
    HomologicalComplex.homologyMap (ambientVariableCochainMap k rank K T j) q =
      ModuleCat.ofHom (LinearMap.lsmul (MvPolynomial V k)
        ((ambientCechComplex k rank K T).homology q) (MvPolynomial.X j)) := by
  change ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} (MvPolynomial V k))
      (ComplexShape.up ℕ) q).map (ambientVariableCochainMap k rank K T j)) = _
  rw [ambientVariableCochainMap_sc, ShortComplex.homologyMap_smul,
    ShortComplex.homologyMap_id]
  rfl

@[reassoc] theorem ambientCechHomologyFieldIso_variable
    (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (j : V) (q : ℕ) :
    HomologicalComplex.homologyMap (ambientFieldVariableMap k rank K T j) q ≫
        (ambientCechHomologyFieldIso k rank K T q).hom =
      (ambientCechHomologyFieldIso k rank K T q).hom ≫
        (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k)).map
          (ModuleCat.ofHom (LinearMap.lsmul (MvPolynomial V k)
            ((ambientCechComplex k rank K T).homology q) (MvPolynomial.X j))) := by
  have hn := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} (MvPolynomial V k))
      (ComplexShape.up ℕ) q).map (ambientVariableCochainMap k rank K T j))
    (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k))
  change HomologicalComplex.homologyMap (ambientFieldVariableMap k rank K T j) q ≫
      (ambientCechHomologyFieldIso k rank K T q).hom =
    (ambientCechHomologyFieldIso k rank K T q).hom ≫
      (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k)).map
        (HomologicalComplex.homologyMap (ambientVariableCochainMap k rank K T j) q) at hn
  rw [ambientVariableCochainMap_homology] at hn
  exact hn

/-- Genuine multiplication by X_j on the original Ext-colimit object,
regarded as a k-linear endomorphism by scalar restriction. -/
noncomputable def supportCohomologyVariableEnd (K : Complex V) (T : Finset V)
    (q : ℕ) (j : V) :
    (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k)).obj
        (supportCohomology k K T q) ⟶
      (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k)).obj
        (supportCohomology k K T q) :=
  (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k)).map
    (ModuleCat.ofHom (LinearMap.lsmul (MvPolynomial V k)
      (supportCohomology k K T q) (MvPolynomial.X j)))

@[reassoc] theorem supportCohomologyFieldCechIso_variable
    (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (j : V) (q : ℕ) :
    (supportCohomologyFieldCechIso k rank K T q).hom ≫
        HomologicalComplex.homologyMap (ambientFieldVariableMap k rank K T j) q =
      supportCohomologyVariableEnd k K T q j ≫
        (supportCohomologyFieldCechIso k rank K T q).hom := by
  let Rf := ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial V k)
  let e := ambientCechHomologyFieldIso k rank K T q
  let m := ModuleCat.ofHom (LinearMap.lsmul (MvPolynomial V k)
    ((ambientCechComplex k rank K T).homology q) (MvPolynomial.X j))
  have ht : e.inv ≫ HomologicalComplex.homologyMap
      (ambientFieldVariableMap k rank K T j) q = Rf.map m ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc]
    rw [ambientCechHomologyFieldIso_variable]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    change e.inv ≫ e.hom ≫ Rf.map m = Rf.map m
    simp only [Iso.inv_hom_id_assoc]
  have hs : Rf.map (supportCohomologyCechIso k rank K T q).hom ≫ Rf.map m =
      supportCohomologyVariableEnd k K T q j ≫
        Rf.map (supportCohomologyCechIso k rank K T q).hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((supportCohomologyCechIso k rank K T q).hom.hom.map_smul
      (MvPolynomial.X j) x).symm
  change (Rf.map (supportCohomologyCechIso k rank K T q).hom ≫ e.inv) ≫ _ =
    supportCohomologyVariableEnd k K T q j ≫
      (Rf.map (supportCohomologyCechIso k rank K T q).hom ≫ e.inv)
  rw [Category.assoc, ht, ← Category.assoc, hs, Category.assoc]

@[reassoc] theorem supportCohomologyFieldCechIso_inv_variable
    (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (j : V) (q : ℕ) :
    (supportCohomologyFieldCechIso k rank K T q).inv ≫
        supportCohomologyVariableEnd k K T q j =
      HomologicalComplex.homologyMap (ambientFieldVariableMap k rank K T j) q ≫
        (supportCohomologyFieldCechIso k rank K T q).inv := by
  apply (cancel_mono (supportCohomologyFieldCechIso k rank K T q).hom).mp
  simp only [Category.assoc]
  rw [← supportCohomologyFieldCechIso_variable]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- On each actual homogeneous cohomology summand the assembled comparison
intertwines original polynomial multiplication with the existing degree map. -/
theorem supportCohomologyDirectSumIso_ι_inv_variable
    (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (q : ℕ)
    (a b : V → ℤ) (j : V) (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    ModuleCat.ofHom (DirectSum.lof k (V → ℤ)
        (fun c => localizedCechCohomology k rank K T c q) a) ≫
        (supportCohomologyDirectSumIso k rank K T q).inv ≫
        supportCohomologyVariableEnd k K T q j =
      localizedCechCohomologyVariableMap k rank K T a b j q hab ≫
        ModuleCat.ofHom (DirectSum.lof k (V → ℤ)
          (fun c => localizedCechCohomology k rank K T c q) b) ≫
        (supportCohomologyDirectSumIso k rank K T q).inv := by
  rw [supportCohomologyDirectSumIso_ι_inv_assoc,
    supportCohomologyFieldCechIso_inv_variable]
  rw [← Category.assoc, localizedCechDegreeInclusion_variable_homology, Category.assoc]
  rw [supportCohomologyDirectSumIso_ι_inv]
  rfl











end LPCA


