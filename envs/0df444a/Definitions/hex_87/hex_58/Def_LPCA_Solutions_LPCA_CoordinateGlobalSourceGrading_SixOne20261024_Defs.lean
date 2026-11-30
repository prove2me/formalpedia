-- Prove2me | Definitions.hex_87.hex_58.Def_LPCA_Solutions_LPCA_CoordinateGlobalSourceGrading_SixOne20261024_Defs
-- name    : LPCA_Solutions_LPCA_CoordinateGlobalSourceGrading_SixOne20261024_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-10-24T22:18:52.644986+00:00
-- url     : https://prove2.me/theorems/87584699-7ec0-433a-a2b2-0e547ba79f9a
-- title:
--   Coordinate Global Source Grading — coordinate chain dependencies
-- statement:
--   This bundle supplies the selected constructions and proved compatibility results for coordinate global source grading used in the coordinate Čech chain comparison. Each construction retains the rings, categories, grading indices and hypotheses in its formal declaration.
--
--   The original source grading in its native complement-scalar field
--   view, before using any Gamma comparison.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Section 6, Theorem 6.1 and its formalization dependencies. Certified Lean source: Solutions/LPCA_CoordinateGlobalSourceGrading.lean, selected declarations in lines 18–132; source SHA-256 ab3d8d38705ab1e2655c6204b810114cd3791cbae9b11de7f832419eb9ae9fe6; exact-source certificate Sapelo2 job 49296539.

import Mathlib
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.Embedding.Restriction
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.Algebra.Homology.HomologicalComplex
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
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Definitions.hex_3d.hex_dd.Def_LPCA
import Definitions.hex_6e.hex_09.Def_LPCA_Proofs_BassLyubeznik_BassStatic_Common_Defs
import Definitions.hex_59.hex_a1.Def_LPCA_Proofs_BassLyubeznik_BassStatic_redRestrictLin_dLin_Defs
import Definitions.hex_16.hex_1d.Def_LPCA_Proofs_BassLyubeznik_BassStatic_signed_complex_d_Defs
import Definitions.hex_8d.hex_6f.Def_LPCA_Proofs_BassLyubeznik_BassStatic_signed_dLin_idxCongr_Defs
import Definitions.hex_c4.hex_62.Def_LPCA_Proofs_BassLyubeznik_BassStatic_signed_restrictLin_dLin_Defs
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
import Definitions.hex_1e.hex_31.Def_LPCA_Proofs_BassLyubeznik_SrFamily_Common_Defs
import Definitions.hex_87.hex_5f.Def_LPCA_Proofs_BassLyubeznik_SrFamily_faceFamily_convex_Defs
import Definitions.hex_89.hex_9a.Def_LPCA_Proofs_BassLyubeznik_SrFamily_faceFamily_mono_Defs
import Definitions.hex_0e.hex_3f.Def_LPCA_Proofs_BassLyubeznik_SrFamily_faceFamily_of_subset_Defs
import Definitions.hex_01.hex_e3.Def_LPCA_Solutions_LPCA_AmbientCechComplex_Defs
import Definitions.hex_aa.hex_92.Def_LPCA_Solutions_LPCA_AmbientFieldScalars_Defs
import Definitions.hex_2d.hex_bc.Def_LPCA_Solutions_LPCA_AmbientLocalizationTelescope_Defs
import Definitions.hex_2b.hex_d8.Def_LPCA_Solutions_LPCA_AmbientLocalizations_Defs
import Definitions.hex_6c.hex_ee.Def_LPCA_Solutions_LPCA_CanonicalFaceOffset_Defs
import Definitions.hex_01.hex_b8.Def_LPCA_Solutions_LPCA_CategoryHomogeneousAssembly_SixOne20261024_Defs
import Definitions.hex_19.hex_9f.Def_LPCA_Solutions_LPCA_CechComplex_Defs
import Definitions.hex_fb.hex_d4.Def_LPCA_Solutions_LPCA_CechDifferential_Defs
import Definitions.hex_36.hex_8c.Def_LPCA_Solutions_LPCA_CechGradedInclusions_Defs
import Definitions.hex_9e.hex_1a.Def_LPCA_Solutions_LPCA_CechGradingAction_SixOne20261024_Defs
import Definitions.hex_9e.hex_3c.Def_LPCA_Solutions_LPCA_CechGradingColimit_Defs
import Definitions.hex_32.hex_c0.Def_LPCA_Solutions_LPCA_CechNativeAmbientFieldComplex_SixOne20261024_Defs
import Definitions.hex_0a.hex_a6.Def_LPCA_Solutions_LPCA_CechNativeAmbientGrading_SixOne20261024_Defs
import Definitions.hex_c7.hex_63.Def_LPCA_Solutions_LPCA_CechNativeRestrictionLegs_SixOne20261024_Defs
import Definitions.hex_0a.hex_8e.Def_LPCA_Solutions_LPCA_CechNativeTermFamilies_SixOne20261024_Defs
import Definitions.hex_f0.hex_04.Def_LPCA_Solutions_LPCA_CechNativeTermLegHom_SixOne20261024_Defs
import Definitions.hex_28.hex_44.Def_LPCA_Solutions_LPCA_CechNaturality_Defs
import Definitions.hex_5e.hex_9b.Def_LPCA_Solutions_LPCA_CechSquareZero_Defs
import Definitions.hex_c2.hex_45.Def_LPCA_Solutions_LPCA_CechTermGrading_Defs
import Definitions.hex_8b.hex_6d.Def_LPCA_Solutions_LPCA_CechTerms_Defs
import Definitions.hex_d9.hex_97.Def_LPCA_Solutions_LPCA_CechTerms_SixOne20261024_Defs
import Definitions.hex_bd.hex_fd.Def_LPCA_Solutions_LPCA_CechVariableMaps_SixOne20261024_Defs
import Definitions.hex_71.hex_56.Def_LPCA_Solutions_LPCA_CechVariableNaturality_Defs
import Definitions.hex_bc.hex_ae.Def_LPCA_Solutions_LPCA_CechVariableNaturality_SixOne20261024_Defs
import Definitions.hex_00.hex_1a.Def_LPCA_Solutions_LPCA_CochainSuccessorIso_SixOne20261024_Defs
import Definitions.hex_cc.hex_08.Def_LPCA_Solutions_LPCA_CohomologyGradingAction_SixOne20261024_Defs
import Definitions.hex_8f.hex_65.Def_LPCA_Solutions_LPCA_CohomologyGradingInclusions_Defs
import Definitions.hex_65.hex_4b.Def_LPCA_Solutions_LPCA_ComplementCechVariables_SixOne20261024_Defs
import Definitions.hex_bb.hex_73.Def_LPCA_Solutions_LPCA_ComplementCech_Defs
import Definitions.hex_b1.hex_1b.Def_LPCA_Solutions_LPCA_ComplementCech_SixOne20261024_Defs
import Definitions.hex_e0.hex_2d.Def_LPCA_Solutions_LPCA_ComplementFaceNaturality_Defs
import Definitions.hex_16.hex_e6.Def_LPCA_Solutions_LPCA_ComplementFaceNaturality_SixOne20261024_Defs
import Definitions.hex_e9.hex_da.Def_LPCA_Solutions_LPCA_ComplementLocalizations_SixOne20261024_Defs
import Definitions.hex_96.hex_c2.Def_LPCA_Solutions_LPCA_ComplementNaturality_SixOne20261024_Defs
import Definitions.hex_6c.hex_7c.Def_LPCA_Solutions_LPCA_ComplementRings_Defs
import Definitions.hex_db.hex_29.Def_LPCA_Solutions_LPCA_ComplementRings_SixOne20261024_Defs
import Definitions.hex_59.hex_10.Def_LPCA_Solutions_LPCA_CoordinateBasis_SixOne20261024_Defs
import Definitions.hex_a9.hex_e1.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixOne20261024_Defs
import Definitions.hex_e5.hex_04.Def_LPCA_Solutions_LPCA_CoordinateCanonicalCechAssembly_SixOne20261024_Defs
import Definitions.hex_94.hex_1b.Def_LPCA_Solutions_LPCA_CoordinateCanonicalNativeChain_SixOne20261024_Defs
import Definitions.hex_59.hex_46.Def_LPCA_Solutions_LPCA_CoordinateCanonicalTensorLegs_SixOne20261024_Defs
import Definitions.hex_c1.hex_a9.Def_LPCA_Solutions_LPCA_CoordinateCanonicalTensorMap_SixOne20261024_Defs
import Definitions.hex_cb.hex_d3.Def_LPCA_Solutions_LPCA_CoordinateCanonicalTensorSquares_SixOne20261024_Defs
import Definitions.hex_93.hex_74.Def_LPCA_Solutions_LPCA_CoordinateCechComparison_SixOne20261024_Defs
import Definitions.hex_66.hex_33.Def_LPCA_Solutions_LPCA_CoordinateCechNaturality_SixOne20261024_Defs
import Definitions.hex_1e.hex_ba.Def_LPCA_Solutions_LPCA_CoordinateCechTensorComplex_SixOne20261024_Defs
import Definitions.hex_98.hex_c6.Def_LPCA_Solutions_LPCA_CoordinateCechTensorFieldAssembly_SixOne20261024_Defs
import Definitions.hex_7f.hex_25.Def_LPCA_Solutions_LPCA_CoordinateComplementComparison_SixOne20261024_Defs
import Definitions.hex_25.hex_5b.Def_LPCA_Solutions_LPCA_CoordinateComplementNaturality_SixOne20261024_Defs
import Definitions.hex_19.hex_f5.Def_LPCA_Solutions_LPCA_CoordinateComplementVariableAction_SixOne20261024_Defs
import Definitions.hex_5f.hex_b9.Def_LPCA_Solutions_LPCA_CoordinateDegreeAssembly_SixOne20261024_Defs
import Definitions.hex_b2.hex_66.Def_LPCA_Solutions_LPCA_CoordinateDegreeIndices_SixOne20261024_Defs
import Definitions.hex_d8.hex_b0.Def_LPCA_Solutions_LPCA_CoordinateExtendedComplementAction_SixOne20261024_Defs
import Definitions.hex_96.hex_1e.Def_LPCA_Solutions_LPCA_CoordinateFixedExponentCechComplex_SixOne20261024_Defs
import Definitions.hex_04.hex_d0.Def_LPCA_Solutions_LPCA_CoordinateFixedExponentDifferential_SixOne20261024_Defs
import Definitions.hex_60.hex_02.Def_LPCA_Solutions_LPCA_CoordinateFixedExponentVariables_SixOne20261024_Defs
import Definitions.hex_3f.hex_86.Def_LPCA_Solutions_LPCA_CoordinateFixedSupportComparison_SixOne20261024_Defs
import Definitions.hex_76.hex_e0.Def_LPCA_Solutions_LPCA_CoordinateFixedUFieldComplex_SixOne20261024_Defs
import Definitions.hex_c1.hex_0b.Def_LPCA_Solutions_LPCA_CoordinateFixedUFieldVariables_SixOne20261024_Defs
import Definitions.hex_5b.hex_41.Def_LPCA_Solutions_LPCA_CoordinateFixedUNativeChain_SixOne20261024_Defs
import Definitions.hex_d8.hex_50.Def_LPCA_Solutions_LPCA_CoordinateFixedUNativeComplexField_SixOne20261024_Defs
import Definitions.hex_92.hex_84.Def_LPCA_Solutions_LPCA_CoordinateFixedUNativeComplex_SixOne20261024_Defs
import Definitions.hex_6d.hex_95.Def_LPCA_Solutions_LPCA_CoordinateFixedUNativeField_SixOne20261024_Defs
import Definitions.hex_b0.hex_18.Def_LPCA_Solutions_LPCA_CoordinateFixedUNativeTermIso_SixOne20261024_Defs
import Definitions.hex_c6.hex_9d.Def_LPCA_Solutions_LPCA_CoordinateFixedUNativeTerms_SixOne20261024_Defs
import Definitions.hex_88.hex_c2.Def_LPCA_Solutions_LPCA_CoordinateFixedURangeVariables_SixOne20261024_Defs
import Definitions.hex_ef.hex_10.Def_LPCA_Solutions_LPCA_CoordinateFixedUTermChart_SixOne20261024_Defs
import Definitions.hex_93.hex_fc.Def_LPCA_Solutions_LPCA_CoordinateFixedUTermDifferentialLegs_SixOne20261024_Defs
import Definitions.hex_cc.hex_51.Def_LPCA_Solutions_LPCA_CoordinateFixedUTermDifferential_SixOne20261024_Defs
import Definitions.hex_20.hex_7e.Def_LPCA_Solutions_LPCA_CoordinateFixedUTerms_SixOne20261024_Defs
import Definitions.hex_53.hex_cf.Def_LPCA_Solutions_LPCA_CoordinateGenericTensorAssembly_SixOne20261024_Defs
import Definitions.hex_d5.hex_77.Def_LPCA_Solutions_LPCA_CoordinateIndexedGrading_SixOne20261024_Defs
import Definitions.hex_0f.hex_84.Def_LPCA_Solutions_LPCA_CoordinateKoszulAugmentation_Defs
import Definitions.hex_dd.hex_d1.Def_LPCA_Solutions_LPCA_CoordinateKoszulExt_Defs
import Definitions.hex_2a.hex_9b.Def_LPCA_Solutions_LPCA_CoordinateKoszulHom_Defs
import Definitions.hex_f3.hex_5a.Def_LPCA_Solutions_LPCA_CoordinateKoszulResolution_Defs
import Definitions.hex_d7.hex_59.Def_LPCA_Solutions_LPCA_CoordinateKoszulTransitions_Defs
import Definitions.hex_df.hex_07.Def_LPCA_Solutions_LPCA_CoordinateKoszul_Defs
import Definitions.hex_a1.hex_77.Def_LPCA_Solutions_LPCA_CoordinateModuleScalars_SixOne20261024_Defs
import Definitions.hex_df.hex_53.Def_LPCA_Solutions_LPCA_CoordinateMonomialSpace_SixOne20261024_Defs
import Definitions.hex_72.hex_7e.Def_LPCA_Solutions_LPCA_CoordinateNativeAmbientDifferential_SixOne20261024_Defs
import Definitions.hex_a5.hex_b0.Def_LPCA_Solutions_LPCA_CoordinateNativeAmbientTerms_SixOne20261024_Defs
import Definitions.hex_9b.hex_f1.Def_LPCA_Solutions_LPCA_CoordinateNativeChainDegreeLegs_SixOne20261024_Defs
import Definitions.hex_53.hex_1b.Def_LPCA_Solutions_LPCA_CoordinateNativeChainPieces_SixOne20261024_Defs
import Definitions.hex_51.hex_e6.Def_LPCA_Solutions_LPCA_CoordinatePowerCofinality_Defs
import Definitions.hex_16.hex_a0.Def_LPCA_Solutions_LPCA_CoordinateSupportAssembly_SixOne20261024_Defs
import Definitions.hex_20.hex_b7.Def_LPCA_Solutions_LPCA_CoordinateSupportRegrouping_SixOne20261024_Defs
import Definitions.hex_0a.hex_9c.Def_LPCA_Solutions_LPCA_CoordinateTensorTarget_SixOne20261024_Defs
import Definitions.hex_76.hex_21.Def_LPCA_Solutions_LPCA_DirectSumChartAssembly_SixOne20261024_Defs
import Definitions.hex_92.hex_d2.Def_LPCA_Solutions_LPCA_DirectSumChartHomExt_SixOne20261024_Defs
import Definitions.hex_dd.hex_a4.Def_LPCA_Solutions_LPCA_DirectSumChartPieces_SixOne20261024_Defs
import Definitions.hex_a9.hex_a0.Def_LPCA_Solutions_LPCA_DirectSumEmbedding_SixOne20261024_Defs
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_9b.hex_82.Def_LPCA_Solutions_LPCA_DirectSumIndexedMap_SixOne20261024_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs
import Definitions.hex_0a.hex_04.Def_LPCA_Solutions_LPCA_ExactColimitHomologyLegs_Defs
import Definitions.hex_03.hex_71.Def_LPCA_Solutions_LPCA_ExactColimitHomology_Defs
import Definitions.hex_fe.hex_1a.Def_LPCA_Solutions_LPCA_FaceOffsetNaturality_Defs
import Definitions.hex_6c.hex_a9.Def_LPCA_Solutions_LPCA_FaceRestrictionCech_Defs
import Definitions.hex_93.hex_6e.Def_LPCA_Solutions_LPCA_FaceRestrictionCech_SixOne20261024_Defs
import Definitions.hex_92.hex_33.Def_LPCA_Solutions_LPCA_FaceRestrictionCoordinates_Defs
import Definitions.hex_29.hex_c1.Def_LPCA_Solutions_LPCA_FaceRestrictionKoszulCech_Defs
import Definitions.hex_37.hex_8f.Def_LPCA_Solutions_LPCA_FaceRestrictionLocalizations_Defs
import Definitions.hex_01.hex_f6.Def_LPCA_Solutions_LPCA_FaceRestrictionLocalizations_SixOne20261024_Defs
import Definitions.hex_50.hex_3f.Def_LPCA_Solutions_LPCA_FaithfulComparisonSquare_SixOne20261024_Defs
import Definitions.hex_ab.hex_39.Def_LPCA_Solutions_LPCA_FamilyHochsterPersistence_Defs
import Definitions.hex_be.hex_94.Def_LPCA_Solutions_LPCA_FilteredColimitHomology_Defs
import Definitions.hex_df.hex_cd.Def_LPCA_Solutions_LPCA_FilteredHomologyNaturality_Defs
import Definitions.hex_a2.hex_6a.Def_LPCA_Solutions_LPCA_FiltrationFunctor_Defs
import Definitions.hex_5d.hex_b4.Def_LPCA_Solutions_LPCA_FinitePiColimit_Defs
import Definitions.hex_bb.hex_ac.Def_LPCA_Solutions_LPCA_FinitePiGrading_Defs
import Definitions.hex_d6.hex_30.Def_LPCA_Solutions_LPCA_GradedFaceRestrictionCech_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_a0.hex_8b.Def_LPCA_Solutions_LPCA_GradedPolynomialComplex_SixOne20261024_Defs
import Definitions.hex_0d.hex_8c.Def_LPCA_Solutions_LPCA_GradedPolynomialFieldPieces_SixOne20261024_Defs
import Definitions.hex_bd.hex_3f.Def_LPCA_Solutions_LPCA_GradedPolynomialModuleCat_SixOne20261024_Defs
import Definitions.hex_15.hex_e3.Def_LPCA_Solutions_LPCA_GradedSupportRestriction_Defs
import Definitions.hex_7d.hex_6d.Def_LPCA_Solutions_LPCA_HochsterActualComparison_Defs
import Definitions.hex_ab.hex_82.Def_LPCA_Solutions_LPCA_HochsterCochainComparison_Defs
import Definitions.hex_ea.hex_67.Def_LPCA_Solutions_LPCA_HochsterCochainNaturality_Defs
import Definitions.hex_6d.hex_0c.Def_LPCA_Solutions_LPCA_HochsterCohomology_Defs
import Definitions.hex_eb.hex_9b.Def_LPCA_Solutions_LPCA_HochsterIncidence_Defs
import Definitions.hex_e9.hex_43.Def_LPCA_Solutions_LPCA_HochsterLinkTerms_Defs
import Definitions.hex_19.hex_47.Def_LPCA_Solutions_LPCA_HochsterNonfaceVanishing_Defs
import Definitions.hex_65.hex_73.Def_LPCA_Solutions_LPCA_HochsterPersistence_Defs
import Definitions.hex_f9.hex_12.Def_LPCA_Solutions_LPCA_HochsterSigns_Defs
import Definitions.hex_0f.hex_a5.Def_LPCA_Solutions_LPCA_HomLocalizationColumns_Defs
import Definitions.hex_5f.hex_16.Def_LPCA_Solutions_LPCA_HomLocalizationDifferential_Defs
import Definitions.hex_01.hex_cc.Def_LPCA_Solutions_LPCA_KoszulAugmentationNaturality_Defs
import Definitions.hex_c2.hex_ba.Def_LPCA_Solutions_LPCA_KoszulExactness_Defs
import Definitions.hex_3e.hex_af.Def_LPCA_Solutions_LPCA_KoszulGrading_Defs
import Definitions.hex_37.hex_c1.Def_LPCA_Solutions_LPCA_KoszulHomDiagram_Defs
import Definitions.hex_76.hex_ea.Def_LPCA_Solutions_LPCA_KoszulHomTransitions_Defs
import Definitions.hex_82.hex_b5.Def_LPCA_Solutions_LPCA_KoszulModuleNaturality_Defs
import Definitions.hex_a4.hex_d7.Def_LPCA_Solutions_LPCA_KoszulMultidegree_Defs
import Definitions.hex_93.hex_b6.Def_LPCA_Solutions_LPCA_LaurentFaceEvaluation_Defs
import Definitions.hex_f6.hex_23.Def_LPCA_Solutions_LPCA_LegacyExtModuleNaturality_Defs
import Definitions.hex_2d.hex_d0.Def_LPCA_Solutions_LPCA_LegacyExtNaturality_Defs
import Definitions.hex_96.hex_39.Def_LPCA_Solutions_LPCA_LinkIdentities_Defs
import Definitions.hex_d1.hex_f2.Def_LPCA_Solutions_LPCA_LocalCohomologyCechComparison_Defs
import Definitions.hex_40.hex_82.Def_LPCA_Solutions_LPCA_LocalCohomologyGrading_Defs
import Definitions.hex_40.hex_48.Def_LPCA_Solutions_LPCA_LocalCohomologyKoszulComparison_Defs
import Definitions.hex_9c.hex_80.Def_LPCA_Solutions_LPCA_LocalCohomologyModuleNaturality_Defs
import Definitions.hex_ae.hex_30.Def_LPCA_Solutions_LPCA_LocalizationConsequences_Defs
import Definitions.hex_e0.hex_7d.Def_LPCA_Solutions_LPCA_LocalizationMaps_Defs
import Definitions.hex_a0.hex_1d.Def_LPCA_Solutions_LPCA_LocalizationTelescope_Defs
import Definitions.hex_16.hex_49.Def_LPCA_Solutions_LPCA_LocalizedBasis_Defs
import Definitions.hex_74.hex_50.Def_LPCA_Solutions_LPCA_LocalizedDegreeSeparation_Defs
import Definitions.hex_97.hex_26.Def_LPCA_Solutions_LPCA_LocalizedDimension_Defs
import Definitions.hex_c0.hex_48.Def_LPCA_Solutions_LPCA_LocalizedGradingSpan_Defs
import Definitions.hex_8d.hex_bc.Def_LPCA_Solutions_LPCA_LocalizedGrading_Defs
import Definitions.hex_64.hex_fe.Def_LPCA_Solutions_LPCA_ModuleDirectSumColimit_Defs
import Definitions.hex_b7.hex_dd.Def_LPCA_Solutions_LPCA_ModuleLinearMapSquare_SixOne20261024_Defs
import Definitions.hex_ff.hex_76.Def_LPCA_Solutions_LPCA_ModuleSquareEvaluation_SixOne20261024_Defs
import Definitions.hex_b1.hex_01.Def_LPCA_Solutions_LPCA_NatRestrictionHomology_Defs
import Definitions.hex_d9.hex_03.Def_LPCA_Solutions_LPCA_NatRestrictionNaturality_Defs
import Definitions.hex_0d.hex_45.Def_LPCA_Solutions_LPCA_NativeLegAssembly_SixOne20261024_Defs
import Definitions.hex_c5.hex_54.Def_LPCA_Solutions_LPCA_NativeLegChartAssembly_SixOne20261024_Defs
import Definitions.hex_4d.hex_7d.Def_LPCA_Solutions_LPCA_NativeLegHomExt_SixOne20261024_Defs
import Definitions.hex_d7.hex_d5.Def_LPCA_Solutions_LPCA_NativePolynomialTensor_SixOne20261024_Defs
import Definitions.hex_c0.hex_58.Def_LPCA_Solutions_LPCA_NativeTensorSumLegs_SixOne20261024_Defs
import Definitions.hex_c1.hex_b5.Def_LPCA_Solutions_LPCA_NativeTensorSumOperators_SixOne20261024_Defs
import Definitions.hex_f9.hex_01.Def_LPCA_Solutions_LPCA_PolynomialFieldIsoUpgradeSquare_SixOne20261024_Defs
import Definitions.hex_9a.hex_8a.Def_LPCA_Solutions_LPCA_PolynomialFieldIsoUpgrade_SixOne20261024_Defs
import Definitions.hex_da.hex_27.Def_LPCA_Solutions_LPCA_PolynomialLinearity_SixOne20261024_Defs
import Definitions.hex_c7.hex_47.Def_LPCA_Solutions_LPCA_PolynomialStableSubmodule_SixOne20261024_Defs
import Definitions.hex_ac.hex_ea.Def_LPCA_Solutions_LPCA_ReducedFaceCochains_Defs
import Definitions.hex_e7.hex_dd.Def_LPCA_Solutions_LPCA_ReducedFaceRestriction_Defs
import Definitions.hex_29.hex_c0.Def_LPCA_Solutions_LPCA_RestrictedSubmoduleFieldIso_SixOne20261024_Defs
import Definitions.hex_f1.hex_6b.Def_LPCA_Solutions_LPCA_SignedSubsetMatrices_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_30.hex_fa.Def_LPCA_Solutions_LPCA_SimplexDegreeContraction_Defs
import Definitions.hex_b9.hex_86.Def_LPCA_Solutions_LPCA_SupportCechNaturality_Defs
import Definitions.hex_8a.hex_47.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_a1.hex_ad.Def_LPCA_Solutions_LPCA_VertexAttachmentNaturality_Defs
import Definitions.hex_05.hex_98.Def_LPCA_Solutions_LPCA_VertexCechRestriction_Defs
import Definitions.hex_a0.hex_d2.Def_LPCA_Solutions_LPCA_VertexCechRestriction_SixOne20261024_Defs
import Definitions.hex_9d.hex_d5.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixOne20261024_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_9c.hex_d3.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_Defs
import Definitions.hex_10.hex_a1.Def_LPCA_Solutions_LPCA_VertexPiecePersistence_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_64.hex_13.Def_LPCA_Solutions_LPCA_VertexTensorTarget_SixOne20261024_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

open CategoryTheory

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- The original source grading in its native complement-scalar field
view, before using any Gamma comparison. -/
noncomputable def coordinateGlobalSourceSumEquiv (K : Complex V) (U : Finset V) (p : ℕ) :
    DirectSum (V → ℤ) (fun a => cechNativeTermFamily k K (coordinateCechSupport U) p a) ≃ₗ[k]
      nativePolynomialField k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p) :=
  (cechNativeTermSumEquiv k K (coordinateCechSupport U) p).trans
    (coordinateNativeAmbientFieldIso k K U p).symm.toLinearEquiv

noncomputable def coordinateGlobalSourceDegreeLeg (K : Complex V) (U : Finset V) (p : ℕ) (a : V → ℤ) :
    cechNativeTermFamily k K (coordinateCechSupport U) p a ⟶
      nativePolynomialField k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p) :=
  ModuleCat.ofHom (R := k) (X := cechNativeTermFamily k K (coordinateCechSupport U) p a)
    (Y := nativePolynomialField k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p))
    (directSumChartLeg k (cechNativeTermFamily k K (coordinateCechSupport U) p) _
      (coordinateGlobalSourceSumEquiv k K U p) a)

theorem coordinateGlobalSourceDegreeLeg_factor (K : Complex V) (U : Finset V) (p : ℕ) (a : V → ℤ) :
    coordinateGlobalSourceDegreeLeg k K U p a =
      cechNativeTermSumLegHom k K (coordinateCechSupport U) p a ≫ (coordinateNativeAmbientFieldIso k K U p).inv := by
  have h := directSumChartLeg_trans_hom k (cechNativeTermFamily k K (coordinateCechSupport U) p)
    (cechNativeAmbientFieldTerm k K (coordinateCechSupport U) p) _
    (cechNativeTermSumEquiv k K (coordinateCechSupport U) p)
    (coordinateNativeAmbientFieldIso k K U p).symm.toLinearEquiv a
  rw [moduleIsoLinearEquiv_hom] at h
  exact h

theorem coordinateGlobalSourceDegreeLeg_field (K : Complex V) (U : Finset V) (p : ℕ) (a : V → ℤ) :
    coordinateGlobalSourceDegreeLeg k K U p a ≫ (coordinateNativeAmbientFieldIso k K U p).hom =
      cechNativeTermForgetHom k K (coordinateCechSupport U) p a := by
  rw [coordinateGlobalSourceDegreeLeg_factor, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    cechNativeTermSumLegHom_eq_forget]

noncomputable def coordinateGlobalSourcePiece (K : Complex V) (U : Finset V) (p : ℕ) (a : V → ℤ) :
    Submodule k (nativePolynomialField k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p)) :=
  directSumChartPiece k (cechNativeTermFamily k K (coordinateCechSupport U) p) _
    (coordinateGlobalSourceSumEquiv k K U p) a

theorem coordinateGlobalSourcePiece_eq_range (K : Complex V) (U : Finset V) (p : ℕ) (a : V → ℤ) :
    coordinateGlobalSourcePiece k K U p a = LinearMap.range (coordinateGlobalSourceDegreeLeg k K U p a).hom := rfl

theorem coordinateGlobalSourcePieces_internal (K : Complex V) (U : Finset V) (p : ℕ) :
    DirectSum.IsInternal (coordinateGlobalSourcePiece k K U p) :=
  directSumChartPieces_internal k (cechNativeTermFamily k K (coordinateCechSupport U) p) _
    (coordinateGlobalSourceSumEquiv k K U p)

theorem coordinateGlobalSourceDegreeLeg_differential (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (p : ℕ) (a : V → ℤ) :
    coordinateGlobalSourceDegreeLeg k K U p a ≫
        (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial {v : V // v ∉ U} k)).map
          (coordinateNativeAmbientDifferentialHom k rank K U p) =
      cechNativeTermDifferentialHom k rank K (coordinateCechSupport U) p a ≫ coordinateGlobalSourceDegreeLeg k K U (p + 1) a := by
  apply (cancel_mono (coordinateNativeAmbientFieldIso k K U (p + 1)).hom).mp
  simp only [Category.assoc]
  rw [coordinateNativeAmbientFieldIso_differential, ← Category.assoc,
    coordinateGlobalSourceDegreeLeg_field, cechNativeTermForgetHom_differential, coordinateGlobalSourceDegreeLeg_field]

theorem coordinateGlobalSourceDegreeLeg_variable (K : Complex V) (U : Finset V)
    (p : ℕ) (a : V → ℤ) (j : {v : V // v ∉ U}) :
    coordinateGlobalSourceDegreeLeg k K U p a ≫
        polynomialVariableFieldHom k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p) j =
      cechNativeTermVariableHom k K (coordinateCechSupport U) p a (shiftDegreeAt a j.1) j.1 (fun _ => rfl) ≫
        coordinateGlobalSourceDegreeLeg k K U p (shiftDegreeAt a j.1) := by
  have hv : polynomialVariableFieldHom k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p) j ≫
      (coordinateNativeAmbientFieldIso k K U p).hom =
    (coordinateNativeAmbientFieldIso k K U p).hom ≫ cechNativeAmbientVariableHom k K (coordinateCechSupport U) p j.1 :=
    coordinateNativeAmbientFieldIso_variable k K U p j
  apply (cancel_mono (coordinateNativeAmbientFieldIso k K U p).hom).mp
  simp only [Category.assoc]
  rw [hv, ← Category.assoc, coordinateGlobalSourceDegreeLeg_field,
    cechNativeTermForgetHom_variable, coordinateGlobalSourceDegreeLeg_field]

theorem coordinateGlobalSourcePiece_variable (K : Complex V) (U : Finset V)
    (p : ℕ) (a : V → ℤ) (j : {v : V // v ∉ U})
    (x : nativePolynomialField k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p))
    (hx : x ∈ coordinateGlobalSourcePiece k K U p a) :
    polynomialVariableFieldHom k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p) j x ∈
      coordinateGlobalSourcePiece k K U p (shiftDegreeAt a j.1) := by
  rw [coordinateGlobalSourcePiece_eq_range] at hx ⊢
  exact moduleRangeSquare_mem k _ _ _ _ _ _ _ _ (coordinateGlobalSourceDegreeLeg_variable k K U p a j) x hx

theorem coordinateGlobalSourcePiece_differential (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (p : ℕ) (a : V → ℤ)
    (x : nativePolynomialField k {v : V // v ∉ U} (coordinateNativeAmbientTerm k K U p))
    (hx : x ∈ coordinateGlobalSourcePiece k K U p a) :
    (ModuleCat.restrictScalars (MvPolynomial.C : k →+* MvPolynomial {v : V // v ∉ U} k)).map
        (coordinateNativeAmbientDifferentialHom k rank K U p) x ∈ coordinateGlobalSourcePiece k K U (p + 1) a := by
  rw [coordinateGlobalSourcePiece_eq_range] at hx ⊢
  exact moduleRangeSquare_mem k _ _ _ _ _ _ _ _ (coordinateGlobalSourceDegreeLeg_differential k rank K U p a) x hx

noncomputable def coordinateGlobalSourceGradedTerm (K : Complex V) (U : Finset V) (p : ℕ) :
    GradedPolynomialModule k (coordinateComplementEmbedding U) :=
  gradedPolynomialOfFieldPieces k (coordinateComplementEmbedding U) (coordinateNativeAmbientTerm k K U p)
    (coordinateGlobalSourcePiece k K U p) (coordinateGlobalSourcePieces_internal k K U p)
    (fun j a x hx => coordinateGlobalSourcePiece_variable k K U p a j x hx)

noncomputable def coordinateGlobalSourceGradedDifferential (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (p : ℕ) : coordinateGlobalSourceGradedTerm k K U p ⟶ coordinateGlobalSourceGradedTerm k K U (p + 1) where
  map := coordinateNativeAmbientDifferentialHom k rank K U p
  map_piece a x hx := coordinateGlobalSourcePiece_differential k rank K U p a x hx

theorem coordinateGlobalSourceGradedDifferential_square (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (p : ℕ) :
    coordinateGlobalSourceGradedDifferential k rank K U p ≫ coordinateGlobalSourceGradedDifferential k rank K U (p + 1) = 0 := by
  apply GradedPolynomialModule.hom_ext
  have h := (coordinateOriginalNativeComplex k rank K U).d_comp_d p (p + 1) ((p + 1) + 1)
  rw [coordinateOriginalNativeComplex_d, coordinateOriginalNativeComplex_d] at h
  exact h

noncomputable def coordinateGlobalSourceGradedComplex (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) :
    CochainComplex (GradedPolynomialModule k (coordinateComplementEmbedding U)) ℕ :=
  CochainComplex.of (coordinateGlobalSourceGradedTerm k K U) (coordinateGlobalSourceGradedDifferential k rank K U)
    (coordinateGlobalSourceGradedDifferential_square k rank K U)

theorem coordinateGlobalSourceGradedComplex_d (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (p : ℕ) :
    (coordinateGlobalSourceGradedComplex k rank K U).d p (p + 1) = coordinateGlobalSourceGradedDifferential k rank K U p := by
  exact CochainComplex.of_d (coordinateGlobalSourceGradedTerm k K U) (coordinateGlobalSourceGradedDifferential k rank K U) p

end LPCA


