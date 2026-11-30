-- Prove2me | Definitions.hex_f5.hex_51.Def_LPCA_Solutions_LPCA_CoordinateGlobalGradedNaturality_SixOne20261024_Defs
-- name    : LPCA_Solutions_LPCA_CoordinateGlobalGradedNaturality_SixOne20261024_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-10-24T22:43:11.293448+00:00
-- url     : https://prove2.me/theorems/f55166bb-b86e-433f-bafb-7ab4a1c033b5
-- title:
--   Coordinate Global Graded Naturality — coordinate chain dependencies
-- statement:
--   This bundle supplies the selected constructions and proved compatibility results for coordinate global graded naturality used in the coordinate Čech chain comparison. Each construction retains the rings, categories, grading indices and hypotheses in its formal declaration.
--
--   The independently defined tensor quotient maps are the components of
--   this comparison. Transport is used only to prove their chain property.
--
--   Universal naturality of the global Z^V-graded S_T-linear chain
--   decomposition under the original face-ring quotient maps, reversed in K.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Section 6, Theorem 6.1 and its formalization dependencies. Certified Lean source: Solutions/LPCA_CoordinateGlobalGradedNaturality.lean, selected declarations in lines 17–161; source SHA-256 61d4881a0bd7675cbd27860e8c84cde429f6806fe4a0cae136f51066d935bf24; exact-source certificate Sapelo2 job 49296539.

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
import Definitions.hex_a3.hex_8c.Def_LPCA_Solutions_LPCA_CoordinateFixedURestrictions_SixOne20261024_Defs
import Definitions.hex_ef.hex_10.Def_LPCA_Solutions_LPCA_CoordinateFixedUTermChart_SixOne20261024_Defs
import Definitions.hex_93.hex_fc.Def_LPCA_Solutions_LPCA_CoordinateFixedUTermDifferentialLegs_SixOne20261024_Defs
import Definitions.hex_cc.hex_51.Def_LPCA_Solutions_LPCA_CoordinateFixedUTermDifferential_SixOne20261024_Defs
import Definitions.hex_20.hex_7e.Def_LPCA_Solutions_LPCA_CoordinateFixedUTerms_SixOne20261024_Defs
import Definitions.hex_53.hex_cf.Def_LPCA_Solutions_LPCA_CoordinateGenericTensorAssembly_SixOne20261024_Defs
import Definitions.hex_fa.hex_2f.Def_LPCA_Solutions_LPCA_CoordinateGlobalGradedComplex_SixOne20261024_Defs
import Definitions.hex_39.hex_88.Def_LPCA_Solutions_LPCA_CoordinateGlobalRestrictionSquares_SixOne20261024_Defs
import Definitions.hex_87.hex_58.Def_LPCA_Solutions_LPCA_CoordinateGlobalSourceGrading_SixOne20261024_Defs
import Definitions.hex_d2.hex_86.Def_LPCA_Solutions_LPCA_CoordinateGlobalTensorGrading_SixOne20261024_Defs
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
import Definitions.hex_e0.hex_38.Def_LPCA_Solutions_LPCA_InternalGradingTransport_SixOne20261024_Defs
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
import Definitions.hex_08.hex_54.Def_LPCA_Solutions_LPCA_ModuleIsoPieceSquares_SixOne20261024_Defs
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

theorem coordinateCanonicalNativeComplexIso_hom_f (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (p : ℕ) :
    (coordinateCanonicalNativeComplexIso k rank K U).hom.f p = (coordinateCanonicalNativeTermIso k rank K U p).hom := by
  simp only [coordinateCanonicalNativeComplexIso, cochainSuccessorIso_hom_f]

theorem coordinateCanonicalNativeComplexIso_inv_f (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (p : ℕ) :
    (coordinateCanonicalNativeComplexIso k rank K U).inv.f p = (coordinateCanonicalNativeTermIso k rank K U p).inv := by
  simp only [coordinateCanonicalNativeComplexIso, cochainSuccessorIso_inv_f]

theorem coordinateGlobalGradedComplexIso_hom_f (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) (p : ℕ) :
    (coordinateGlobalGradedComplexIso k rank K U).hom.f p = (coordinateGlobalGradedTermIso k rank K U p).hom := by
  simp only [coordinateGlobalGradedComplexIso, cochainSuccessorIso_hom_f]

attribute [local irreducible] coordinateCanonicalNativeTermIso coordinateGlobalGradedTermIso

/-- The independently defined tensor quotient maps are the components of
this comparison. Transport is used only to prove their chain property. -/
theorem coordinateCechTensorRestriction_transport_f (rank : V ↪ ℕ) {K L : Complex V}
    (h : K.faces ⊆ L.faces) (U : Finset V) (p : ℕ) :
    ((coordinateCanonicalNativeComplexIso k rank L U).inv ≫ coordinateOriginalNativeRestriction k rank h U ≫
      (coordinateCanonicalNativeComplexIso k rank K U).hom).f p = coordinateCechTensorNativeRestrictionHom k h U p := by
  change (coordinateCanonicalNativeComplexIso k rank L U).inv.f p ≫
    (coordinateOriginalNativeRestriction k rank h U).f p ≫ (coordinateCanonicalNativeComplexIso k rank K U).hom.f p = _
  rw [coordinateCanonicalNativeComplexIso_inv_f, coordinateCanonicalNativeComplexIso_hom_f]
  exact isoSquare_factor (coordinateCanonicalNativeTermIso k rank L U p) (coordinateCanonicalNativeTermIso k rank K U p)
    (coordinateNativeAmbientRestrictionHom k h U p) (coordinateCechTensorNativeRestrictionHom k h U p)
    (coordinateCanonicalNativeTermIso_restriction k rank h U p)

noncomputable def coordinateCechTensorNativeRestriction (rank : V ↪ ℕ) {K L : Complex V}
    (h : K.faces ⊆ L.faces) (U : Finset V) : coordinateCechTensorComplex k rank L U ⟶ coordinateCechTensorComplex k rank K U where
  f p := coordinateCechTensorNativeRestrictionHom k h U p
  comm' := by
    intro p q hpq
    change p + 1 = q at hpq
    subst q
    have hs := ((coordinateCanonicalNativeComplexIso k rank L U).inv ≫ coordinateOriginalNativeRestriction k rank h U ≫
      (coordinateCanonicalNativeComplexIso k rank K U).hom).comm p (p + 1)
    rw [coordinateCechTensorRestriction_transport_f, coordinateCechTensorRestriction_transport_f] at hs
    exact hs



theorem coordinateGlobalTensorPiece_restriction (rank : V ↪ ℕ) {K L : Complex V}
    (h : K.faces ⊆ L.faces) (U : Finset V) (p : ℕ) (a : V → ℤ)
    (y : coordinateCechTensorTerm k L U p) (hy : y ∈ coordinateGlobalTensorPiece k L U p a) :
    coordinateCechTensorNativeRestrictionHom k h U p y ∈ coordinateGlobalTensorPiece k K U p a :=
  moduleIsoPieces_forward_square (MvPolynomial {v : V // v ∉ U} k)
    (coordinateNativeAmbientTerm k L U p) (coordinateNativeAmbientTerm k K U p)
    (coordinateCechTensorTerm k L U p) (coordinateCechTensorTerm k K U p)
    (coordinateCanonicalNativeTermIso k rank L U p) (coordinateCanonicalNativeTermIso k rank K U p)
    (coordinateNativeAmbientRestrictionHom k h U p) (coordinateCechTensorNativeRestrictionHom k h U p)
    (fun x => x ∈ coordinateGlobalSourcePiece k L U p a) (fun x => x ∈ coordinateGlobalSourcePiece k K U p a)
    (fun x => x ∈ coordinateGlobalTensorPiece k L U p a) (fun x => x ∈ coordinateGlobalTensorPiece k K U p a)
    (coordinateCanonicalNativeTermIso_piece k rank L U p a) (coordinateCanonicalNativeTermIso_piece k rank K U p a)
    (fun x hx => coordinateGlobalSourcePiece_restriction k rank h U p a x hx)
    (coordinateCanonicalNativeTermIso_restriction k rank h U p) y hy

noncomputable def coordinateGlobalTensorGradedTermRestriction (rank : V ↪ ℕ) {K L : Complex V}
    (h : K.faces ⊆ L.faces) (U : Finset V) (p : ℕ) :
    coordinateGlobalTensorGradedTerm k rank L U p ⟶ coordinateGlobalTensorGradedTerm k rank K U p where
  map := coordinateCechTensorNativeRestrictionHom k h U p
  map_piece a y hy := coordinateGlobalTensorPiece_restriction k rank h U p a y hy

noncomputable def coordinateGlobalTensorGradedRestriction (rank : V ↪ ℕ) {K L : Complex V}
    (h : K.faces ⊆ L.faces) (U : Finset V) :
    coordinateGlobalTensorGradedComplex k rank L U ⟶ coordinateGlobalTensorGradedComplex k rank K U where
  f p := coordinateGlobalTensorGradedTermRestriction k rank h U p
  comm' := by
    intro p q hpq
    change p + 1 = q at hpq
    subst q
    rw [coordinateGlobalTensorGradedComplex_d, coordinateGlobalTensorGradedComplex_d]
    apply GradedPolynomialModule.hom_ext
    have hs := (coordinateCechTensorNativeRestriction k rank h U).comm p (p + 1)
    rw [coordinateCechTensorComplex_d, coordinateCechTensorComplex_d] at hs
    exact hs

/-- Universal naturality of the global Z^V-graded S_T-linear chain
decomposition under the original face-ring quotient maps, reversed in K. -/
theorem coordinateGlobalGradedComplexIso_restriction (rank : V ↪ ℕ) {K L : Complex V}
    (h : K.faces ⊆ L.faces) (U : Finset V) :
    coordinateGlobalSourceGradedRestriction k rank h U ≫ (coordinateGlobalGradedComplexIso k rank K U).hom =
      (coordinateGlobalGradedComplexIso k rank L U).hom ≫ coordinateGlobalTensorGradedRestriction k rank h U := by
  apply HomologicalComplex.hom_ext
  intro p
  change coordinateGlobalSourceGradedTermRestriction k rank h U p ≫ (coordinateGlobalGradedComplexIso k rank K U).hom.f p =
    (coordinateGlobalGradedComplexIso k rank L U).hom.f p ≫ coordinateGlobalTensorGradedTermRestriction k rank h U p
  rw [coordinateGlobalGradedComplexIso_hom_f, coordinateGlobalGradedComplexIso_hom_f]
  apply GradedPolynomialModule.hom_ext
  change coordinateNativeAmbientRestrictionHom k h U p ≫ ((coordinateGlobalGradedTermIso k rank K U p).hom).map =
    ((coordinateGlobalGradedTermIso k rank L U p).hom).map ≫ coordinateCechTensorNativeRestrictionHom k h U p
  rw [coordinateGlobalGradedTermIso_hom_map, coordinateGlobalGradedTermIso_hom_map]
  exact (coordinateCanonicalNativeTermIso_restriction k rank h U p).symm

theorem coordinateOriginalNativeRestriction_refl (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) :
    coordinateOriginalNativeRestriction k rank (Finset.Subset.refl K.faces) U = 𝟙 _ := by
  unfold coordinateOriginalNativeRestriction
  rw [ambientCechRestriction_refl]
  exact CategoryTheory.Functor.map_id _ _

theorem coordinateOriginalNativeRestriction_comp (rank : V ↪ ℕ) {K L M : Complex V}
    (hKL : K.faces ⊆ L.faces) (hLM : L.faces ⊆ M.faces) (U : Finset V) :
    coordinateOriginalNativeRestriction k rank hLM U ≫ coordinateOriginalNativeRestriction k rank hKL U =
      coordinateOriginalNativeRestriction k rank (hKL.trans hLM) U := by
  unfold coordinateOriginalNativeRestriction
  rw [← Functor.map_comp, ambientCechRestriction_comp]

theorem coordinateGlobalSourceGradedRestriction_refl (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) :
    coordinateGlobalSourceGradedRestriction k rank (Finset.Subset.refl K.faces) U = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro p
  apply GradedPolynomialModule.hom_ext
  exact congrArg (fun f => f.f p) (coordinateOriginalNativeRestriction_refl k rank K U)

theorem coordinateGlobalSourceGradedRestriction_comp (rank : V ↪ ℕ) {K L M : Complex V}
    (hKL : K.faces ⊆ L.faces) (hLM : L.faces ⊆ M.faces) (U : Finset V) :
    coordinateGlobalSourceGradedRestriction k rank hLM U ≫ coordinateGlobalSourceGradedRestriction k rank hKL U =
      coordinateGlobalSourceGradedRestriction k rank (hKL.trans hLM) U := by
  apply HomologicalComplex.hom_ext
  intro p
  apply GradedPolynomialModule.hom_ext
  exact congrArg (fun f => f.f p) (coordinateOriginalNativeRestriction_comp k rank hKL hLM U)

theorem coordinateGlobalTensorGradedRestriction_refl (rank : V ↪ ℕ) (K : Complex V) (U : Finset V) :
    coordinateGlobalTensorGradedRestriction k rank (Finset.Subset.refl K.faces) U = 𝟙 _ := by
  apply (cancel_epi (coordinateGlobalGradedComplexIso k rank K U).hom).mp
  rw [← coordinateGlobalGradedComplexIso_restriction, coordinateGlobalSourceGradedRestriction_refl,
    Category.id_comp, Category.comp_id]

theorem coordinateGlobalTensorGradedRestriction_comp (rank : V ↪ ℕ) {K L M : Complex V}
    (hKL : K.faces ⊆ L.faces) (hLM : L.faces ⊆ M.faces) (U : Finset V) :
    coordinateGlobalTensorGradedRestriction k rank hLM U ≫ coordinateGlobalTensorGradedRestriction k rank hKL U =
      coordinateGlobalTensorGradedRestriction k rank (hKL.trans hLM) U := by
  apply (cancel_epi (coordinateGlobalGradedComplexIso k rank M U).hom).mp
  rw [← Category.assoc, ← coordinateGlobalGradedComplexIso_restriction, Category.assoc,
    ← coordinateGlobalGradedComplexIso_restriction, ← Category.assoc, coordinateGlobalSourceGradedRestriction_comp]
  exact coordinateGlobalGradedComplexIso_restriction k rank (hKL.trans hLM) U



end LPCA


