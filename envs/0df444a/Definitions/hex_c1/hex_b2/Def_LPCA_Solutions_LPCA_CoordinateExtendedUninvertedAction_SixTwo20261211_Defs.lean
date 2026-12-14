-- Prove2me | Definitions.hex_c1.hex_b2.Def_LPCA_Solutions_LPCA_CoordinateExtendedUninvertedAction_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_CoordinateExtendedUninvertedAction_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-14T01:20:35.789953+00:00
-- url     : https://prove2.me/theorems/c1b250e9-c6bb-504b-b463-b82736acb8d3
-- title:
--   Coordinate Extended Uninverted Action — Theorem 6.2 development
-- statement:
--   Selected constructions and results for coordinate extended uninverted action, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_CoordinateExtendedUninvertedAction.lean, selected declarations in lines 19–122; source SHA-256 e3443f6780ad5059586d8a5cab71436236de67529ffb8dda45897d6d92e40312; exact-source certificate Sapelo2 job 50985839.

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
import Definitions.hex_e7.hex_7f.Def_LPCA_Solutions_LPCA_AssemblyEquations_SixTwo20261211_Defs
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
import Definitions.hex_20.hex_75.Def_LPCA_Solutions_LPCA_CoordinateBooleanDiagram_SixTwo20261211_Defs
import Definitions.hex_93.hex_74.Def_LPCA_Solutions_LPCA_CoordinateCechComparison_SixOne20261024_Defs
import Definitions.hex_58.hex_e6.Def_LPCA_Solutions_LPCA_CoordinateCechComparison_SixTwo20261211_Defs
import Definitions.hex_66.hex_33.Def_LPCA_Solutions_LPCA_CoordinateCechNaturality_SixOne20261024_Defs
import Definitions.hex_8e.hex_ec.Def_LPCA_Solutions_LPCA_CoordinateComplementComparison_MinusOne20261025_Defs
import Definitions.hex_7f.hex_25.Def_LPCA_Solutions_LPCA_CoordinateComplementComparison_SixOne20261024_Defs
import Definitions.hex_7e.hex_9c.Def_LPCA_Solutions_LPCA_CoordinateComplementNaturality_MinusOne20261025_Defs
import Definitions.hex_25.hex_5b.Def_LPCA_Solutions_LPCA_CoordinateComplementNaturality_SixOne20261024_Defs
import Definitions.hex_19.hex_f5.Def_LPCA_Solutions_LPCA_CoordinateComplementVariableAction_SixOne20261024_Defs
import Definitions.hex_13.hex_d9.Def_LPCA_Solutions_LPCA_CoordinateComplementVariableAction_SixTwo20261211_Defs
import Definitions.hex_5f.hex_b9.Def_LPCA_Solutions_LPCA_CoordinateDegreeAssembly_SixOne20261024_Defs
import Definitions.hex_b2.hex_66.Def_LPCA_Solutions_LPCA_CoordinateDegreeIndices_SixOne20261024_Defs
import Definitions.hex_d8.hex_b0.Def_LPCA_Solutions_LPCA_CoordinateExtendedComplementAction_SixOne20261024_Defs
import Definitions.hex_17.hex_46.Def_LPCA_Solutions_LPCA_CoordinateExtendedComplementAction_SixTwo20261211_Defs
import Definitions.hex_3f.hex_86.Def_LPCA_Solutions_LPCA_CoordinateFixedSupportComparison_SixOne20261024_Defs
import Definitions.hex_85.hex_0c.Def_LPCA_Solutions_LPCA_CoordinateFixedSupportComparison_SixTwo20261211_Defs
import Definitions.hex_0f.hex_84.Def_LPCA_Solutions_LPCA_CoordinateKoszulAugmentation_Defs
import Definitions.hex_dd.hex_d1.Def_LPCA_Solutions_LPCA_CoordinateKoszulExt_Defs
import Definitions.hex_2a.hex_9b.Def_LPCA_Solutions_LPCA_CoordinateKoszulHom_Defs
import Definitions.hex_f3.hex_5a.Def_LPCA_Solutions_LPCA_CoordinateKoszulResolution_Defs
import Definitions.hex_d7.hex_59.Def_LPCA_Solutions_LPCA_CoordinateKoszulTransitions_Defs
import Definitions.hex_df.hex_07.Def_LPCA_Solutions_LPCA_CoordinateKoszul_Defs
import Definitions.hex_06.hex_d9.Def_LPCA_Solutions_LPCA_CoordinateMonomialAction_SixTwo20261211_Defs
import Definitions.hex_df.hex_53.Def_LPCA_Solutions_LPCA_CoordinateMonomialSpace_SixOne20261024_Defs
import Definitions.hex_c1.hex_1b.Def_LPCA_Solutions_LPCA_CoordinateMonomialSpace_SixTwo20261211_Defs
import Definitions.hex_ab.hex_00.Def_LPCA_Solutions_LPCA_CoordinateNativeUninvertedAction_SixTwo20261211_Defs
import Definitions.hex_51.hex_e6.Def_LPCA_Solutions_LPCA_CoordinatePowerCofinality_Defs
import Definitions.hex_16.hex_a0.Def_LPCA_Solutions_LPCA_CoordinateSupportAssembly_SixOne20261024_Defs
import Definitions.hex_87.hex_42.Def_LPCA_Solutions_LPCA_CoordinateSupportAssembly_SixTwo20261211_Defs
import Definitions.hex_fc.hex_51.Def_LPCA_Solutions_LPCA_CoordinateUninvertedCechAction_SixTwo20261211_Defs
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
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
import Definitions.hex_42.hex_74.Def_LPCA_Solutions_LPCA_HomogeneousActionAssembly_SixTwo20261211_Defs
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
import Definitions.hex_0d.hex_45.Def_LPCA_Solutions_LPCA_NativeLegAssembly_SixOne20261024_Defs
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
import Definitions.hex_5f.hex_92.Def_LPCA_Solutions_LPCA_VertexAssemblyRetraction_SixTwo20261211_Defs
import Definitions.hex_a1.hex_ad.Def_LPCA_Solutions_LPCA_VertexAttachmentNaturality_Defs
import Definitions.hex_05.hex_98.Def_LPCA_Solutions_LPCA_VertexCechRestriction_Defs
import Definitions.hex_40.hex_a9.Def_LPCA_Solutions_LPCA_VertexCechRestriction_MinusOne20261025_Defs
import Definitions.hex_a0.hex_d2.Def_LPCA_Solutions_LPCA_VertexCechRestriction_SixOne20261024_Defs
import Definitions.hex_9d.hex_d5.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixOne20261024_Defs
import Definitions.hex_0d.hex_91.Def_LPCA_Solutions_LPCA_VertexComplementAction_SixTwo20261211_Defs
import Definitions.hex_9c.hex_9a.Def_LPCA_Solutions_LPCA_VertexComplement_Defs
import Definitions.hex_fa.hex_d3.Def_LPCA_Solutions_LPCA_VertexComplement_MinusOne20261025_Defs
import Definitions.hex_ae.hex_a7.Def_LPCA_Solutions_LPCA_VertexComplement_SixTwo20261211_Defs
import Definitions.hex_0b.hex_c3.Def_LPCA_Solutions_LPCA_VertexCrossAction_SixTwo20261211_Defs
import Definitions.hex_45.hex_48.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_MinusOne20261025_Defs
import Definitions.hex_76.hex_27.Def_LPCA_Solutions_LPCA_VertexDegreeIndices_SixTwo20261211_Defs
import Definitions.hex_9d.hex_c9.Def_LPCA_Solutions_LPCA_VertexExponentAction_SixTwo20261211_Defs
import Definitions.hex_08.hex_d3.Def_LPCA_Solutions_LPCA_VertexExtendedDistinguishedAction_SixTwo20261211_Defs
import Definitions.hex_e4.hex_6b.Def_LPCA_Solutions_LPCA_VertexExtendedRestriction_SixTwo20261211_Defs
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

theorem extendCoordinateDegree_uninverted_increment (U : Finset V)
    (c : {v : V // v ∈ U} → ℕ) (b : {v : V // v ∉ U} → ℤ) (j : {v : V // v ∈ U}) :
    ∀ v, extendCoordinateDegree U (fun w => (coordinateIncrementExponent U c j w : ℤ)) b v =
      extendCoordinateDegree U (fun w => (c w : ℤ)) b v + if v = j.1 then 1 else 0 := by
  intro v
  by_cases hv : v ∈ U
  · simp only [extendCoordinateDegree, dif_pos hv, coordinateIncrementExponent, Nat.cast_add]
    by_cases hj : v = j.1 <;> simp [Subtype.ext_iff, hj]
  · have hne : v ≠ j.1 := fun he => hv (he.symm ▸ j.property)
    simp [extendCoordinateDegree, hv, hne]

theorem coordinateExponentSupport_increment_subset (U : Finset V)
    (c : {v : V // v ∈ U} → ℕ) (j : {v : V // v ∈ U}) :
    coordinateExponentSupport U c ⊆ coordinateExponentSupport U (coordinateIncrementExponent U c j) := by
  rw [coordinateExponentSupport_increment]
  exact Finset.subset_insert _ _

variable (k : Type u) [Field k]

theorem coordinateFixedSupportUninvertedCohomologyIso_variable (rank : V ↪ ℕ) (K : Complex V)
    (U A B : Finset V) (a b : V → ℤ) (j : V) (q : ℕ)
    (hj : j ∈ U) (ha : ∀ v ∈ U, 0 ≤ a v) (hb : ∀ v ∈ U, 0 ≤ b v)
    (hA : coordinatePositivePart U a = A) (hB : coordinatePositivePart U b = B) (hAB : A ⊆ B)
    (hab : ∀ v, b v = a v + if v = j then 1 else 0) :
    localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U) a b j q hab ≫
        (coordinateFixedSupportComplementCechCohomologyIso k rank K U B b q hb hB).hom ≫
        (eqToIso (congrArg (fun d => localizedCechCohomology k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex K U B) Finset.univ d q)
          (coordinateUninverted_complement_eq U a b j hj hab))).hom =
      (coordinateFixedSupportComplementCechCohomologyIso k rank K U A a q ha hA).hom ≫
        localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U hAB) Finset.univ (a ∘ coordinateComplementEmbedding U) q := by
  subst A
  subst B
  have hv := coordinateUninvertedComplementCechCohomologyIso_variable k rank K U a b j q hj ha hb hab
  rw [mapIso_eqToIso_congr _ _ (coordinateUninverted_complement_eq U a b j hj hab)] at hv
  exact hv

theorem coordinateFixedExponentCohomologyIso_uninverted (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c : {v : V // v ∈ U} → ℕ)
    (b : {v : V // v ∉ U} → ℤ) (j : {v : V // v ∈ U}) :
    localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b)
        (extendCoordinateDegree U (fun v => (coordinateIncrementExponent U c j v : ℤ)) b)
        j.1 q (extendCoordinateDegree_uninverted_increment U c b j) ≫
        (coordinateFixedExponentCohomologyIso k rank K U q (coordinateIncrementExponent U c j) b).hom =
      (coordinateFixedExponentCohomologyIso k rank K U q c b).hom ≫
        localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U (coordinateExponentSupport_increment_subset U c j))
          Finset.univ b q := by
  let a₀ := extendCoordinateDegree U (fun v => (c v : ℤ)) b
  let c' := coordinateIncrementExponent U c j
  let a₁ := extendCoordinateDegree U (fun v => (c' v : ℤ)) b
  let B := coordinateExponentSupport U c'
  let F := fun d => localizedCechCohomology k ((coordinateComplementEmbedding U).trans rank)
    (coordinateComplementComplex K U B) Finset.univ d q
  let e10 := eqToIso (congrArg F (coordinateUninverted_complement_eq U a₀ a₁ j.1 j.property
    (extendCoordinateDegree_uninverted_increment U c b j)))
  let e0 := eqToIso (congrArg F (extendCoordinateDegree_complement U (fun v => (c v : ℤ)) b))
  let e1 := eqToIso (congrArg F (extendCoordinateDegree_complement U (fun v => (c' v : ℤ)) b))
  have ht : e10.hom ≫ e0.hom = e1.hom := by
    simp only [e10, e0, e1, eqToIso.hom, eqToHom_trans]
  have hs := coordinateFixedSupportUninvertedCohomologyIso_variable k rank K U
    (coordinateExponentSupport U c) B a₀ a₁ j.1 q j.property
    (extendCoordinateDegree_nonnegative U c b) (extendCoordinateDegree_nonnegative U c' b)
    (coordinatePositivePart_extend U c b) (coordinatePositivePart_extend U c' b)
    (coordinateExponentSupport_increment_subset U c j) (extendCoordinateDegree_uninverted_increment U c b j)
  have hr := localizedCechCohomologyRestriction_degree_cast k ((coordinateComplementEmbedding U).trans rank)
    (coordinateComplementComplex_faces_antitone K U (coordinateExponentSupport_increment_subset U c j))
    Finset.univ q (extendCoordinateDegree_complement U (fun v => (c v : ℤ)) b)
  exact coordinateEdgeWithCasts
    (localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U) a₀ a₁ j.1 q
      (extendCoordinateDegree_uninverted_increment U c b j))
    (coordinateFixedSupportComplementCechCohomologyIso k rank K U (coordinateExponentSupport U c) a₀ q
      (extendCoordinateDegree_nonnegative U c b) (coordinatePositivePart_extend U c b)).hom
    (coordinateFixedSupportComplementCechCohomologyIso k rank K U B a₁ q
      (extendCoordinateDegree_nonnegative U c' b) (coordinatePositivePart_extend U c' b)).hom
    (eqToIso (congrArg
      (fun d => localizedCechCohomology k ((coordinateComplementEmbedding U).trans rank)
        (coordinateComplementComplex K U (coordinateExponentSupport U c)) Finset.univ d q)
      (extendCoordinateDegree_complement U (fun v => (c v : ℤ)) b))).hom
    e1.hom e10.hom e0.hom
    (localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex_faces_antitone K U (coordinateExponentSupport_increment_subset U c j))
      Finset.univ (a₀ ∘ coordinateComplementEmbedding U) q)
    (localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
      (coordinateComplementComplex_faces_antitone K U (coordinateExponentSupport_increment_subset U c j))
      Finset.univ b q) hs ht hr

theorem coordinateExtendedCechCohomologyIso_uninverted (rank : V ↪ ℕ) (K : Complex V)
    (U : Finset V) (q : ℕ) (c : {v : V // v ∈ U} → ℕ)
    (b : {v : V // v ∉ U} → ℤ) (j : {v : V // v ∈ U}) :
    localizedCechCohomologyVariableMap k rank K (coordinateCechSupport U)
        (extendCoordinateDegree U (fun v => (c v : ℤ)) b)
        (extendCoordinateDegree U (fun v => (coordinateIncrementExponent U c j v : ℤ)) b)
        j.1 q (extendCoordinateDegree_uninverted_increment U c b j) ≫
        (coordinateExtendedCechCohomologyIso k rank K U q (coordinateIncrementExponent U c j) b).hom =
      (coordinateExtendedCechCohomologyIso k rank K U q c b).hom ≫
        localizedCechCohomologyRestriction k ((coordinateComplementEmbedding U).trans rank)
          (coordinateComplementComplex_faces_antitone K U (coordinateExponentSupport_increment_subset U c j))
          Finset.univ b q := by
  rw [← coordinateFixedExponentCohomologyIso_hom_eq k rank K U q (coordinateIncrementExponent U c j) b,
    ← coordinateFixedExponentCohomologyIso_hom_eq k rank K U q c b]
  exact coordinateFixedExponentCohomologyIso_uninverted k rank K U q c b j

end LPCA


