-- Prove2me | Definitions.hex_ab.hex_00.Def_LPCA_Solutions_LPCA_CoordinateNativeUninvertedAction_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_CoordinateNativeUninvertedAction_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-14T01:17:40.508411+00:00
-- url     : https://prove2.me/theorems/ab009b52-ec66-594e-aa63-d0792d37b0cf
-- title:
--   Coordinate Native Uninverted Action — Theorem 6.2 development
-- statement:
--   Selected constructions and results for coordinate native uninverted action, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   For j ∈ U and degrees a and b = a + e_j with nonnegative U-coordinates, multiplication by x_j on the Čech complex, followed by the canonical comparison coordinateComplementCechComplexIso at b, equals the comparison at a followed by the restriction from Gamma_A to Gamma_B (A and B the positive U-supports of a and b), after identifying the equal complement degrees of a and b. All complexes here are fixed-degree Čech complexes of k-vector spaces, not complexes of S_T-modules. The sources are the degree-a and degree-b Čech complexes of k[K] with respect to the variables of T = V \ U. The targets are the fixed-degree Čech complexes of Gamma_A and Gamma_B on T, in the common complement degree. The cohomology version is coordinateUninvertedComplementCechCohomologyIso_variable.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_CoordinateNativeUninvertedAction.lean, selected declarations in lines 18–116; source SHA-256 67a5c2ade6004d7d1f6a0a31b67494cc399cef1dcc5b5a3459d2cdb2d4951ff9; exact-source certificate Sapelo2 job 50985839.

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
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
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
import Mathlib.Logic.Equiv.Prod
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
import Definitions.hex_ad.hex_6a.Def_LPCA_Solutions_LPCA_CategoricalCoordinateSquare_SixTwo20261211_Defs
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
import Definitions.hex_20.hex_75.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixTwo20261211_Defs
import Definitions.hex_93.hex_74.Def_LPCA_Solutions_LPCA_CoordinateCechComparison_SixOne20261024_Defs
import Definitions.hex_58.hex_e6.Def_LPCA_Solutions_LPCA_CoordinateCechComparison_SixTwo20261211_Defs
import Definitions.hex_66.hex_33.Def_LPCA_Solutions_LPCA_CoordinateCechNaturality_SixOne20261024_Defs
import Definitions.hex_8e.hex_ec.Def_LPCA_Solutions_LPCA_CoordinateComplementComparison_MinusOne20261025_Defs
import Definitions.hex_7f.hex_25.Def_LPCA_Solutions_LPCA_CoordinateComplementComparison_SixOne20261024_Defs
import Definitions.hex_7e.hex_9c.Def_LPCA_Solutions_LPCA_CoordinateComplementNaturality_MinusOne20261025_Defs
import Definitions.hex_25.hex_5b.Def_LPCA_Solutions_LPCA_CoordinateComplementNaturality_SixOne20261024_Defs
import Definitions.hex_0f.hex_84.Def_LPCA_Solutions_LPCA_CoordinateKoszulAugmentation_Defs
import Definitions.hex_dd.hex_d1.Def_LPCA_Solutions_LPCA_CoordinateKoszulExt_Defs
import Definitions.hex_2a.hex_9b.Def_LPCA_Solutions_LPCA_CoordinateKoszulHom_Defs
import Definitions.hex_f3.hex_5a.Def_LPCA_Solutions_LPCA_CoordinateKoszulResolution_Defs
import Definitions.hex_d7.hex_59.Def_LPCA_Solutions_LPCA_CoordinateKoszulTransitions_Defs
import Definitions.hex_df.hex_07.Def_LPCA_Solutions_LPCA_CoordinateKoszul_Defs
import Definitions.hex_51.hex_e6.Def_LPCA_Solutions_LPCA_CoordinatePowerCofinality_Defs
import Definitions.hex_fc.hex_51.Def_LPCA_Solutions_LPCA_CoordinateUninvertedCechAction_SixTwo20261211_Defs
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
import Definitions.hex_ab.hex_39.Def_LPCA_Solutions_LPCA_FamilyHochsterPersistence_Defs
import Definitions.hex_2b.hex_7f.Def_LPCA_Solutions_LPCA_FamilyHochsterPersistence_MinusOne20261025_Defs
import Definitions.hex_be.hex_94.Def_LPCA_Solutions_LPCA_FilteredColimitHomology_Defs
import Definitions.hex_df.hex_cd.Def_LPCA_Solutions_LPCA_FilteredHomologyNaturality_Defs
import Definitions.hex_a2.hex_6a.Def_LPCA_Solutions_LPCA_FiltrationFunctor_Defs
import Definitions.hex_c4.hex_29.Def_LPCA_Solutions_LPCA_FiniteCochainHomology_CriticalModel20261025_Defs
import Definitions.hex_5d.hex_b4.Def_LPCA_Solutions_LPCA_FinitePiColimit_Defs
import Definitions.hex_bb.hex_ac.Def_LPCA_Solutions_LPCA_FinitePiGrading_Defs
import Definitions.hex_d6.hex_30.Def_LPCA_Solutions_LPCA_GradedFaceRestrictionCech_Defs
import Definitions.hex_ef.hex_19.Def_LPCA_Solutions_LPCA_GradedLocalizationMaps_Defs
import Definitions.hex_15.hex_e3.Def_LPCA_Solutions_LPCA_GradedSupportRestriction_Defs
import Definitions.hex_de.hex_c0.Def_LPCA_Solutions_LPCA_GradedSupportRestriction_MinusOne20261025_Defs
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
import Definitions.hex_b1.hex_01.Def_LPCA_Solutions_LPCA_NatRestrictionHomology_Defs
import Definitions.hex_d9.hex_03.Def_LPCA_Solutions_LPCA_NatRestrictionNaturality_Defs
import Definitions.hex_9d.hex_6d.Def_LPCA_Solutions_LPCA_PositivePolynomialTensor_SixTwo20261211_Defs
import Definitions.hex_ac.hex_ea.Def_LPCA_Solutions_LPCA_ReducedFaceCochains_Defs
import Definitions.hex_67.hex_d6.Def_LPCA_Solutions_LPCA_ReducedFaceCochains_MinusOne20261025_Defs
import Definitions.hex_e7.hex_dd.Def_LPCA_Solutions_LPCA_ReducedFaceRestriction_Defs
import Definitions.hex_f1.hex_6b.Def_LPCA_Solutions_LPCA_SignedSubsetMatrices_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_30.hex_fa.Def_LPCA_Solutions_LPCA_SimplexDegreeContraction_Defs
import Definitions.hex_b9.hex_86.Def_LPCA_Solutions_LPCA_SupportCechNaturality_Defs
import Definitions.hex_8a.hex_47.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_Defs
import Definitions.hex_d8.hex_71.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_SixTwo20261211_Defs
import Definitions.hex_0e.hex_34.Def_LPCA_Solutions_LPCA_VariableMultiplication_SixOne20261024_Defs
import Definitions.hex_a1.hex_ad.Def_LPCA_Solutions_LPCA_VertexAttachmentNaturality_Defs
import Definitions.hex_05.hex_98.Def_LPCA_Solutions_LPCA_VertexCechRestriction_Defs
import Definitions.hex_40.hex_a9.Def_LPCA_Solutions_LPCA_VertexCechRestriction_MinusOne20261025_Defs
import Definitions.hex_a0.hex_d2.Def_LPCA_Solutions_LPCA_VertexCechRestriction_SixOne20261024_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
import Definitions.hex_9c.hex_d3.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_Defs
import Definitions.hex_d0.hex_4b.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_MinusOne20261025_Defs
import Definitions.hex_c4.hex_03.Def_LPCA_Solutions_LPCA_VertexModuleScalars_SixTwo20261211_Defs
import Definitions.hex_10.hex_a1.Def_LPCA_Solutions_LPCA_VertexPiecePersistence_Defs
import Definitions.hex_b4.hex_45.Def_LPCA_Solutions_LPCA_VertexPiecePersistence_MinusOne20261025_Defs
import Definitions.hex_f6.hex_ff.Def_LPCA_Solutions_LPCA_VertexPositiveComplementShift_SixTwo20261211_Defs
import Definitions.hex_c6.hex_ba.Def_LPCA_Solutions_LPCA_VertexPositiveShift_SixTwo20261211_Defs
import Definitions.hex_81.hex_aa.Def_LPCA_Solutions_LPCA_VertexSplitting_Defs
import Definitions.hex_17.hex_b9.Def_LPCA_Solutions_LPCA_VertexSplitting_MinusOne20261025_Defs
import Definitions.hex_a8.hex_36.Def_LPCA_Solutions_LPCA_VertexSupportAssembly_SixTwo20261211_Defs
import Definitions.hex_24.hex_44.Def_LPCA_Solutions_LPCA_VertexSupportPieces_MinusOne20261025_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs
import Definitions.hex_64.hex_13.Def_LPCA_Solutions_LPCA_VertexTensorTarget_SixOne20261024_Defs
import Definitions.hex_1b.hex_dc.Def_LPCA_Solutions_LPCA_VertexTensorTarget_SixTwo20261211_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

open CategoryTheory HomologicalComplex

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

theorem coordinateUninverted_complement_eq (U : Finset V) (a b : V → ℤ) (j : V)
    (hj : j ∈ U) (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    b ∘ coordinateComplementEmbedding U = a ∘ coordinateComplementEmbedding U :=
  (eraseCoordinateDegree_complement U b).symm.trans
    ((congrArg (fun d => d ∘ coordinateComplementEmbedding U)
      (eraseCoordinateDegree_increment_mem U a b j hj hab)).trans
        (eraseCoordinateDegree_complement U a))

variable (k : Type u) [Field k]

/-- The uninverted-variable square over the genuine native complement ring,
using the exact fixed coordinate comparison rather than a replacement chart. -/
theorem coordinateUninvertedComplementCechComplexIso_variable (rank : V ↪ ℕ)
    (K : Complex V) (U : Finset V) (a b : V → ℤ) (j : V)
    (hj : j ∈ U) (ha : ∀ v ∈ U, 0 ≤ a v) (hb : ∀ v ∈ U, 0 ≤ b v)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    localizedCechVariableMap k rank K (coordinateCechSupport U) a b j hab ≫
        (coordinateComplementCechComplexIso k rank K U b hb).hom ≫
        (eqToIso (congrArg
          (fun d => localizedCechComplex k ((coordinateComplementEmbedding U).trans rank)
            (coordinateComplementComplex K U (coordinatePositivePart U b)) Finset.univ d)
          (coordinateUninverted_complement_eq U a b j hj hab))).hom =
      (coordinateComplementCechComplexIso k rank K U a ha).hom ≫
        localizedCechRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U
            (coordinatePositivePart_mono_increment U a b j hab))
          Finset.univ (a ∘ coordinateComplementEmbedding U) := by
  let e := coordinateComplementEmbedding U
  let Ka := coordinateLink K U (coordinatePositivePart U a)
  let Kb := coordinateLink K U (coordinatePositivePart U b)
  let dA := eraseCoordinateDegree U a
  let dB := eraseCoordinateDegree U b
  let hba := eraseCoordinateDegree_increment_mem U a b j hj hab
  let hAB := coordinateLink_faces_antitone K U (coordinatePositivePart_mono_increment U a b j hab)
  let hn := coordinateComplementComplex_faces_antitone K U (coordinatePositivePart_mono_increment U a b j hab)
  let FB := fun d => localizedCechComplex k (e.trans rank) (restrictComplex Kb e) Finset.univ d
  let FA := fun d => localizedCechComplex k (e.trans rank) (restrictComplex Ka e) Finset.univ d
  let eB := eqToIso (congrArg FB (eraseCoordinateDegree_complement U b))
  let eA := eqToIso (congrArg FA (eraseCoordinateDegree_complement U a))
  let eAB := eqToIso (congrArg FB (eraseCoordinateDegree_complement U a))
  let eBA := eqToIso (congrArg (fun d => FB (d ∘ e)) hba)
  let eBC := eqToIso (congrArg FB (coordinateUninverted_complement_eq U a b j hj hab))
  let eAmb := eqToIso (congrArg (fun d => localizedCechComplex k rank Kb (coordinateCechSupport U) d) hba)
  let RB := restrictionCechComplexIso k rank Kb e (coordinateLink_faces_in_complement K U _)
    Finset.univ dB (eraseCoordinateDegree_zero_outside_complement U b)
  let RBA := restrictionCechComplexIso k rank Kb e (coordinateLink_faces_in_complement K U _)
    Finset.univ dA (eraseCoordinateDegree_zero_outside_complement U a)
  let RA := restrictionCechComplexIso k rank Ka e (coordinateLink_faces_in_complement K U _)
    Finset.univ dA (eraseCoordinateDegree_zero_outside_complement U a)
  have he : eB.hom ≫ eBC.hom = eBA.hom ≫ eAB.hom :=
    eqToIso_square FB (eraseCoordinateDegree_complement U b)
      (coordinateUninverted_complement_eq U a b j hj hab)
      (congrArg (fun d => d ∘ e) hba) (eraseCoordinateDegree_complement U a)
  have hr : RB.hom ≫ eBA.hom = eAmb.hom ≫ RBA.hom :=
    restrictionCechComplexIso_degree_cast k rank Kb e (coordinateLink_faces_in_complement K U _)
      Finset.univ dB dA hba _ _
  have hp := coordinateUninvertedCechComplexIso_variable k rank K U (coordinateCechSupport U)
    a b j hj (coordinateCechSupport_disjoint U) ha hb hab
  have hq : localizedCechRestriction k rank hAB (coordinateCechSupport U) dA ≫ RBA.hom =
      RA.hom ≫ localizedCechRestriction k (e.trans rank) hn Finset.univ (dA ∘ e) :=
    restrictionCechComplexIso_restriction k rank hAB e
      (coordinateLink_faces_in_complement K U _) (coordinateLink_faces_in_complement K U _)
      Finset.univ dA (eraseCoordinateDegree_zero_outside_complement U a)
  have hc : localizedCechRestriction k (e.trans rank) hn Finset.univ (dA ∘ e) ≫ eAB.hom =
      eA.hom ≫ localizedCechRestriction k (e.trans rank) hn Finset.univ (a ∘ e) :=
    localizedCechRestriction_degree_cast k (e.trans rank) hn Finset.univ
      (eraseCoordinateDegree_complement U a)
  exact coordinateCompositeSquare
    (localizedCechVariableMap k rank K (coordinateCechSupport U) a b j hab)
    (coordinateDegreeCechComplexIso k rank K U (coordinateCechSupport U) a
      (coordinateCechSupport_disjoint U) ha).hom
    (coordinateDegreeCechComplexIso k rank K U (coordinateCechSupport U) b
      (coordinateCechSupport_disjoint U) hb).hom
    eAmb.hom (localizedCechRestriction k rank hAB (coordinateCechSupport U) dA)
    RA.hom RB.hom RBA.hom eA.hom eB.hom eBC.hom eBA.hom eAB.hom
    (localizedCechRestriction k (e.trans rank) hn Finset.univ (dA ∘ e))
    (localizedCechRestriction k (e.trans rank) hn Finset.univ (a ∘ e)) hp hr he hq hc

theorem coordinateUninvertedComplementCechCohomologyIso_variable (rank : V ↪ ℕ)
    (K : Complex V) (U : Finset V) (a b : V → ℤ) (j : V) (q : ℕ)
    (hj : j ∈ U) (ha : ∀ v ∈ U, 0 ≤ a v) (hb : ∀ v ∈ U, 0 ≤ b v)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U) a b j q hab ≫
        (coordinateComplementCechCohomologyIso k rank K U b q hb).hom ≫
        ((homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).mapIso
          (eqToIso (congrArg
            (fun d => localizedCechComplex k ((coordinateComplementEmbedding U).trans rank)
              (coordinateComplementComplex K U (coordinatePositivePart U b)) Finset.univ d)
            (coordinateUninverted_complement_eq U a b j hj hab)))).hom =
      (coordinateComplementCechCohomologyIso k rank K U a q ha).hom ≫
        localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U
            (coordinatePositivePart_mono_increment U a b j hab))
          Finset.univ (a ∘ coordinateComplementEmbedding U) q := by
  let H := homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q
  change H.map _ ≫ H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp, ← H.map_comp]
  exact congrArg (fun f => H.map f)
    (coordinateUninvertedComplementCechComplexIso_variable k rank K U a b j hj ha hb hab)

end LPCA


