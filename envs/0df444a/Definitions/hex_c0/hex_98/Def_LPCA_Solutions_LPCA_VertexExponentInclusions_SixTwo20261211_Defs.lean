-- Prove2me | Definitions.hex_c0.hex_98.Def_LPCA_Solutions_LPCA_VertexExponentInclusions_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_VertexExponentInclusions_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:59:50.805943+00:00
-- url     : https://prove2.me/theorems/c098e5ba-29e9-5824-81ee-81c6f6f9c962
-- title:
--   Vertex Exponent Inclusions — Theorem 2.5 development
-- statement:
--   Selected constructions and results for vertex exponent inclusions, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   For each distinguished exponent (none for exponent 0, some n for exponent n+1), the k-linear equivalence from the direct sum over b of the homogeneous Čech cohomology pieces of degree (exponent; b) to the deletion local cohomology (exponent 0) or the link local cohomology (exponent n+1). On each summand it is the degreewise comparison zeroExtendedCechCohomologyIso or positiveExtendedCechCohomologyIso followed by the inclusion of the degree-b homogeneous piece into the deletion (resp. link) local cohomology (vertexExponentCohomologyEquiv_zero_lof, vertexExponentCohomologyEquiv_positive_lof).
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_VertexExponentInclusions.lean, selected declarations in lines 18–103; source SHA-256 d07d1b61ef55e16ebc002de7af2b7565cae92a337485b73a69ef615cfb3babe1; exact-source certificate Sapelo2 job 50985839.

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
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.MonoidAlgebra.Basic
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
import Definitions.hex_8f.hex_65.Def_LPCA_Solutions_LPCA_CohomologyGradingInclusions_Defs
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
import Definitions.hex_f1.hex_6b.Def_LPCA_Solutions_LPCA_SignedSubsetMatrices_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_30.hex_fa.Def_LPCA_Solutions_LPCA_SimplexDegreeContraction_Defs
import Definitions.hex_8a.hex_47.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_Defs
import Definitions.hex_d8.hex_71.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_SixTwo20261211_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_5f.hex_92.Def_LPCA_Solutions_LPCA_VertexAssemblyRetraction_SixTwo20261211_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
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

noncomputable def vertexExponentSourceFamily (rank : V ↪ ℕ) (K : Complex V)
    (i : V) (q : ℕ) (c : ℤ) : ({v : V // v ≠ i} → ℤ) → ModuleCat.{u} k :=
  fun b => localizedCechCohomology k rank K (vertexSupport i) (extendVertexDegree i c b) q

noncomputable def deletionDegreeFamily (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ) :
    ({v : V // v ≠ i} → ℤ) → ModuleCat.{u} k :=
  fun b => localizedCechCohomology k ((complementEmbedding i).trans rank)
    (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q

noncomputable def linkDegreeFamily (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ) :
    ({v : V // v ≠ i} → ℤ) → ModuleCat.{u} k :=
  fun b => localizedCechCohomology k ((complementEmbedding i).trans rank)
    (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q

noncomputable def deletionDegreeLeg (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ) : deletionDegreeFamily k rank K i q b ⟶
      deletionSupportField k K i q :=
  supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
    (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q

noncomputable def linkDegreeLeg (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ) : linkDegreeFamily k rank K i q b ⟶
      linkSupportField k K i q :=
  supportCohomologyDegreeInclusion k ((complementEmbedding i).trans rank)
    (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q

/-- Use the actual homogeneous legs, with their certified retraction laws,
so the forward map is fixed directly on every native homogeneous inclusion. -/
noncomputable def vertexExponentCohomologyEquiv (rank : V ↪ ℕ) (K : Complex V)
    (i : V) (q : ℕ) (o : Option ℕ) :
    DirectSum ({v : V // v ≠ i} → ℤ)
        (fun b => vertexExponentSourceFamily k rank K i q (vertexExponent o) b) ≃ₗ[k]
      vertexSupportSummand k K i q o := by
  cases o with
  | none =>
    exact nativeLegAssemblyEquiv k (vertexExponentSourceFamily k rank K i q 0)
      (deletionDegreeFamily k rank K i q)
      (fun b => zeroExtendedCechCohomologyIso k rank K i b q)
      (deletionSupportField k K i q) (deletionDegreeLeg k rank K i q)
      (supportCohomologyDirectSumIso k ((complementEmbedding i).trans rank)
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ q)
      (fun b => degreeInclusion_comp_grading k ((complementEmbedding i).trans rank)
        (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q)
  | some n =>
    exact nativeLegAssemblyEquiv k (vertexExponentSourceFamily k rank K i q ((n : ℤ) + 1))
      (linkDegreeFamily k rank K i q)
      (fun b => positiveExtendedCechCohomologyIso k rank K i n b q)
      (linkSupportField k K i q) (linkDegreeLeg k rank K i q)
      (supportCohomologyDirectSumIso k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ q)
      (fun b => degreeInclusion_comp_grading k ((complementEmbedding i).trans rank)
        (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q)

theorem vertexExponentCohomologyEquiv_zero_lof
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : vertexExponentSourceFamily k rank K i q 0 b) :
    vertexExponentCohomologyEquiv k rank K i q none
        (DirectSum.lof k ({v : V // v ≠ i} → ℤ)
          (fun b => vertexExponentSourceFamily k rank K i q 0 b) b x) =
      deletionDegreeLeg k rank K i q b ((zeroExtendedCechCohomologyIso k rank K i b q).hom x) :=
  nativeLegAssemblyEquiv_lof k (vertexExponentSourceFamily k rank K i q 0)
    (deletionDegreeFamily k rank K i q)
    (fun b => zeroExtendedCechCohomologyIso k rank K i b q)
    (deletionSupportField k K i q) (deletionDegreeLeg k rank K i q)
    (supportCohomologyDirectSumIso k ((complementEmbedding i).trans rank)
      (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ q)
    (fun b => degreeInclusion_comp_grading k ((complementEmbedding i).trans rank)
      (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b q) b x

theorem vertexExponentCohomologyEquiv_positive_lof
    (rank : V ↪ ℕ) (K : Complex V) (i : V) (q n : ℕ)
    (b : {v : V // v ≠ i} → ℤ)
    (x : vertexExponentSourceFamily k rank K i q ((n : ℤ) + 1) b) :
    vertexExponentCohomologyEquiv k rank K i q (some n)
        (DirectSum.lof k ({v : V // v ≠ i} → ℤ)
          (fun b => vertexExponentSourceFamily k rank K i q ((n : ℤ) + 1) b) b x) =
      linkDegreeLeg k rank K i q b ((positiveExtendedCechCohomologyIso k rank K i n b q).hom x) :=
  nativeLegAssemblyEquiv_lof k (vertexExponentSourceFamily k rank K i q ((n : ℤ) + 1))
    (linkDegreeFamily k rank K i q)
    (fun b => positiveExtendedCechCohomologyIso k rank K i n b q)
    (linkSupportField k K i q) (linkDegreeLeg k rank K i q)
    (supportCohomologyDirectSumIso k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ q)
    (fun b => degreeInclusion_comp_grading k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q) b x

end LPCA.CanonicalVertex


