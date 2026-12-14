-- Prove2me | Definitions.hex_a1.hex_81.Def_LPCA_Solutions_LPCA_VertexGlobalVariables_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_VertexGlobalVariables_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-14T01:23:19.887904+00:00
-- url     : https://prove2.me/theorems/a181539b-278d-581c-b8d0-08a3696a940b
-- title:
--   Vertex Global Variables — Theorem 2.5 development
-- statement:
--   Selected constructions and results for vertex global variables, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_VertexGlobalVariables.lean, selected declarations in lines 21–205; source SHA-256 8dfed7852612da598c1ee71e84017a600a1d1ad0114962b72d68c93e1dd4a813; exact-source certificate Sapelo2 job 50985839.

import Mathlib
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Basic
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
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Prod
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
import Definitions.hex_e9.hex_f6.Def_LPCA_Solutions_LPCA_CohomologyGradingAction_SixTwo20261211_Defs
import Definitions.hex_8f.hex_65.Def_LPCA_Solutions_LPCA_CohomologyGradingInclusions_Defs
import Definitions.hex_65.hex_4b.Def_LPCA_Solutions_LPCA_ComplementCechVariables_SixOne20261024_Defs
import Definitions.hex_bb.hex_73.Def_LPCA_Solutions_LPCA_ComplementCech_Defs
import Definitions.hex_b1.hex_1b.Def_LPCA_Solutions_LPCA_ComplementCech_SixOne20261024_Defs
import Definitions.hex_e9.hex_da.Def_LPCA_Solutions_LPCA_ComplementLocalizations_SixOne20261024_Defs
import Definitions.hex_96.hex_c2.Def_LPCA_Solutions_LPCA_ComplementNaturality_SixOne20261024_Defs
import Definitions.hex_6c.hex_7c.Def_LPCA_Solutions_LPCA_ComplementRings_Defs
import Definitions.hex_db.hex_29.Def_LPCA_Solutions_LPCA_ComplementRings_SixOne20261024_Defs
import Definitions.hex_0f.hex_84.Def_LPCA_Solutions_LPCA_CoordinateKoszulAugmentation_Defs
import Definitions.hex_dd.hex_d1.Def_LPCA_Solutions_LPCA_CoordinateKoszulExt_Defs
import Definitions.hex_2a.hex_9b.Def_LPCA_Solutions_LPCA_CoordinateKoszulHom_Defs
import Definitions.hex_f3.hex_5a.Def_LPCA_Solutions_LPCA_CoordinateKoszulResolution_Defs
import Definitions.hex_d7.hex_59.Def_LPCA_Solutions_LPCA_CoordinateKoszulTransitions_Defs
import Definitions.hex_df.hex_07.Def_LPCA_Solutions_LPCA_CoordinateKoszul_Defs
import Definitions.hex_51.hex_e6.Def_LPCA_Solutions_LPCA_CoordinatePowerCofinality_Defs
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs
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
import Definitions.hex_0d.hex_45.Def_LPCA_Solutions_LPCA_NativeLegAssembly_SixOne20261024_Defs
import Definitions.hex_30.hex_ad.Def_LPCA_Solutions_LPCA_NativeLegExt_SixTwo20261211_Defs
import Definitions.hex_da.hex_27.Def_LPCA_Solutions_LPCA_PolynomialLinearity_SixOne20261024_Defs
import Definitions.hex_f1.hex_6b.Def_LPCA_Solutions_LPCA_SignedSubsetMatrices_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_30.hex_fa.Def_LPCA_Solutions_LPCA_SimplexDegreeContraction_Defs
import Definitions.hex_8a.hex_47.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_Defs
import Definitions.hex_d8.hex_71.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_SixTwo20261211_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_01.hex_36.Def_LPCA_Solutions_LPCA_VertexAssemblyInclusions_SixTwo20261211_Defs
import Definitions.hex_5f.hex_92.Def_LPCA_Solutions_LPCA_VertexAssemblyRetraction_SixTwo20261211_Defs
import Definitions.hex_9d.hex_d5.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixOne20261024_Defs
import Definitions.hex_0d.hex_91.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixTwo20261211_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_7a.hex_ca.Def_LPCA_Solutions_LPCA_VertexDegreeAssembly_SixTwo20261211_Defs
import Definitions.hex_22.hex_36.Def_LPCA_Solutions_LPCA_VertexDegreeCases_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
import Definitions.hex_9d.hex_c9.Def_LPCA_Solutions_LPCA_VertexExponentAction_SixTwo20261211_Defs
import Definitions.hex_c0.hex_98.Def_LPCA_Solutions_LPCA_VertexExponentInclusions_SixTwo20261211_Defs
import Definitions.hex_c4.hex_03.Def_LPCA_Solutions_LPCA_VertexModuleScalars_SixTwo20261211_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs
import Definitions.hex_a8.hex_36.Def_LPCA_Solutions_LPCA_VertexSupportAssembly_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA.CanonicalVertex

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem vertexSupportFieldEquiv_zero_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (x : localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i 0 b) q) :
    vertexSupportFieldEquiv k rank K i q
        ((MvPolynomial.X j.1 : MvPolynomial V k) •
          supportCohomologyDegreeInclusion k rank K (vertexSupport i)
            (extendVertexDegree i 0 b) q x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from
          vertexSupportFieldEquiv k rank K i q
            (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
              (extendVertexDegree i 0 b) q x)) := by
  let bp := incrementDegree b j
  have hab : ∀ v, bp v = b v + if v = j then 1 else 0 := fun _ => rfl
  have he := extendVertexDegree_increment i 0 b bp j hab
  let vmap := localizedCechCohomologyVariableMap k rank K (vertexSupport i)
    (extendVertexDegree i 0 b) (extendVertexDegree i 0 bp) j.1 q he
  have hx := congrArg (fun f => f x)
    (zeroExtendedCechCohomologyIso_variable k rank K i b bp j q hab)
  change (zeroExtendedCechCohomologyIso k rank K i bp q).hom (vmap x) =
    localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
      (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b bp j q hab
      ((zeroExtendedCechCohomologyIso k rank K i b q).hom x) at hx
  calc
    _ = vertexSupportFieldEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i 0 bp) q (vmap x)) :=
      congrArg (vertexSupportFieldEquiv k rank K i q)
        (supportCohomologyDegreeInclusion_variable k rank K (vertexSupport i) q
          (extendVertexDegree i 0 b) (extendVertexDegree i 0 bp) j.1 he x)
    _ = (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ bp q
        ((zeroExtendedCechCohomologyIso k rank K i bp q).hom (vmap x)), 0) :=
      vertexSupportFieldEquiv_zero_inclusion k rank K i q bp (vmap x)
    _ = (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ bp q
        (localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b bp j q hab
          ((zeroExtendedCechCohomologyIso k rank K i b q).hom x)), 0) :=
      congrArg (fun z =>
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ bp q z,
            (0 : DirectSum ℕ (fun _ => linkSupportField k K i q)))) hx
    _ = (supportCohomologyVariableEnd k
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ q j
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q
          ((zeroExtendedCechCohomologyIso k rank K i b q).hom x)), 0) :=
      congrArg (fun z => (z, (0 : DirectSum ℕ (fun _ => linkSupportField k K i q))))
        (supportCohomologyDegreeInclusion_variable k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ q b bp j hab
          ((zeroExtendedCechCohomologyIso k rank K i b q).hom x)).symm
    _ = (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from
          (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
            (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q
            ((zeroExtendedCechCohomologyIso k rank K i b q).hom x), 0)) :=
      (vertexSupportTargetModule_variable_zero k K i q j _).symm
    _ = _ := congrArg
      (fun z => (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from z))
      (vertexSupportFieldEquiv_zero_inclusion k rank K i q b x).symm

theorem vertexSupportFieldEquiv_positive_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q n : ℕ)
    (b : {v : V // v ≠ i} → ℤ) (j : {v : V // v ≠ i})
    (x : localizedCechCohomology k rank K (vertexSupport i)
      (extendVertexDegree i ((n : ℤ) + 1) b) q) :
    vertexSupportFieldEquiv k rank K i q
        ((MvPolynomial.X j.1 : MvPolynomial V k) •
          supportCohomologyDegreeInclusion k rank K (vertexSupport i)
            (extendVertexDegree i ((n : ℤ) + 1) b) q x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from
          vertexSupportFieldEquiv k rank K i q
            (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
              (extendVertexDegree i ((n : ℤ) + 1) b) q x)) := by
  let bp := incrementDegree b j
  have hab : ∀ v, bp v = b v + if v = j then 1 else 0 := fun _ => rfl
  have he := extendVertexDegree_increment i ((n : ℤ) + 1) b bp j hab
  let vmap := localizedCechCohomologyVariableMap k rank K (vertexSupport i)
    (extendVertexDegree i ((n : ℤ) + 1) b) (extendVertexDegree i ((n : ℤ) + 1) bp) j.1 q he
  let P : linkSupportField k K i q → vertexSupportTargetModule k K i q :=
    fun z => (0, DirectSum.lof k ℕ (fun _ => linkSupportField k K i q) n z)
  have hx := congrArg (fun f => f x)
    (positiveExtendedCechCohomologyIso_variable k rank K i n b bp j q hab)
  change (positiveExtendedCechCohomologyIso k rank K i n bp q).hom (vmap x) =
    localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b bp j q hab
      ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x) at hx
  calc
    _ = vertexSupportFieldEquiv k rank K i q
        (supportCohomologyDegreeInclusion k rank K (vertexSupport i)
          (extendVertexDegree i ((n : ℤ) + 1) bp) q (vmap x)) :=
      congrArg (vertexSupportFieldEquiv k rank K i q)
        (supportCohomologyDegreeInclusion_variable k rank K (vertexSupport i) q
          (extendVertexDegree i ((n : ℤ) + 1) b) (extendVertexDegree i ((n : ℤ) + 1) bp) j.1 he x)
    _ = P (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ bp q
        ((positiveExtendedCechCohomologyIso k rank K i n bp q).hom (vmap x))) :=
      vertexSupportFieldEquiv_positive_inclusion k rank K i q n bp (vmap x)
    _ = P (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ bp q
        (localizedCechCohomologyVariableMap k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b bp j q hab
          ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x))) :=
      congrArg (fun z => P
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ bp q z)) hx
    _ = P (supportCohomologyVariableEnd k
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ q j
        (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q
          ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x))) :=
      congrArg P (supportCohomologyDegreeInclusion_variable k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ q b bp j hab
        ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x)).symm
    _ = (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        P (supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
          (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q
          ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x)) :=
      (vertexSupportTargetModule_variable_positive k K i q j n _).symm
    _ = _ := congrArg
      (fun z => (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from z))
      (vertexSupportFieldEquiv_positive_inclusion k rank K i q n b x).symm

theorem vertexSupportFieldEquiv_variable_inclusion
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (a : V → ℤ) (j : {v : V // v ≠ i})
    (y : localizedCechCohomology k rank K (vertexSupport i) a q) :
    vertexSupportFieldEquiv k rank K i q
        ((MvPolynomial.X j.1 : MvPolynomial V k) •
          supportCohomologyDegreeInclusion k rank K (vertexSupport i) a q y) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from
          vertexSupportFieldEquiv k rank K i q
            (supportCohomologyDegreeInclusion k rank K (vertexSupport i) a q y)) := by
  refine (vertexDegree_induction i
    (fun a => ∀ y : localizedCechCohomology k rank K (vertexSupport i) a q,
      vertexSupportFieldEquiv k rank K i q
          ((MvPolynomial.X j.1 : MvPolynomial V k) •
            supportCohomologyDegreeInclusion k rank K (vertexSupport i) a q y) =
        (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
          (show vertexSupportTargetModule k K i q from
            vertexSupportFieldEquiv k rank K i q
              (supportCohomologyDegreeInclusion k rank K (vertexSupport i) a q y)))
    ?_ (fun b => vertexSupportFieldEquiv_zero_variable k rank K i q b j)
    (fun n b => vertexSupportFieldEquiv_positive_variable k rank K i q n b j) a) y
  intro a ha y
  have hs : Subsingleton
    (localizedCechCohomology k rank K (vertexSupport i) a q) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (negativeDegreeComplementCechCohomology_isZero k rank K i a q ha)
  have hy : y = 0 := @Subsingleton.elim _ hs y 0
  subst y
  simp only [map_zero, smul_zero]

theorem vertexSupportFieldEquiv_variable
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (j : {v : V // v ≠ i}) (x : supportCohomologyField k K (vertexSupport i) q) :
    vertexSupportFieldEquiv k rank K i q ((MvPolynomial.X j.1 : MvPolynomial V k) • x) =
      (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from vertexSupportFieldEquiv k rank K i q x) := by
  let N := ModuleCat.of k
    (deletionSupportField k K i q × DirectSum ℕ (fun _ => linkSupportField k K i q))
  let E := vertexSupportFieldEquiv k rank K i q
  let f : supportCohomologyField k K (vertexSupport i) q →+ N :=
    { toFun := fun z => E ((MvPolynomial.X j.1 : MvPolynomial V k) • z)
      map_zero' := by simp only [smul_zero, map_zero]
      map_add' := fun z w => by simp only [smul_add, map_add] }
  let g : supportCohomologyField k K (vertexSupport i) q →+ N :=
    { toFun := fun z => (MvPolynomial.X j : MvPolynomial {v : V // v ≠ i} k) •
        (show vertexSupportTargetModule k K i q from E z)
      map_zero' := by simp only [map_zero, smul_zero]
      map_add' := fun z w => by simp only [map_add, smul_add] }
  have hfg : f = g := nativeLegAddHom_ext k
    (fun a => localizedCechCohomology k rank K (vertexSupport i) a q)
    (supportCohomologyField k K (vertexSupport i) q) N
    (fun a => supportCohomologyDegreeInclusion k rank K (vertexSupport i) a q)
    (supportCohomologyDirectSumIso k rank K (vertexSupport i) q)
    (fun a => degreeInclusion_comp_grading k rank K (vertexSupport i) a q) f g
    (fun a y => vertexSupportFieldEquiv_variable_inclusion k rank K i q a j y)
  exact DFunLike.congr_fun hfg x

end LPCA.CanonicalVertex


