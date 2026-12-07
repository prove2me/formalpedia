-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.rootCurve_altTrace_eq_pic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:25:01.462955+00:00
-- url     : https://prove2.me/submissions/2f20742d-87f4-4e70-bc33-e9d215d7d561

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_0e.hex_29.Def_WeilConjectures_CurveTrace_PerfectConstantCurveNativeAction
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_e2.hex_52.Def_WeilConjectures_CurveTrace_PerfectGlobalDerivedCohomology
import Definitions.hex_23.hex_eb.Def_WeilConjectures_CurveTrace_PerfectModuleDerivedHomologyNaturality
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_8e.hex_40.Def_WeilConjectures_CurveTrace_TwistFiniteSystemTrace
import Definitions.hex_a6.hex_70.Def_WeilConjectures_CurveTrace_TwistRootCurveCohomology
import Definitions.hex_74.hex_65.Def_WeilConjectures_CurveTrace_TwistRootCurveTrace
import Definitions.hex_e0.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootCurveTraceComplement
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_bb.hex_2b.Def_WeilConjectures_Etale_CurvePic0Facts
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_2e.hex_21.Def_WeilConjectures_Etale_PullbackDeg0
import Definitions.hex_46.hex_2f.Def_WeilConjectures_Etale_PullbackH0
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_9d.hex_b0.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
import Theorems.hex_c1.hex_2a.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
import Theorems.hex_05.hex_7a.Thm_AlgebraicCurve_DivisorialWeilPairingData_pair_semilinearSmul
import Theorems.hex_38.hex_74.Thm_AlgebraicCurve_DivisorialWeilPairingData_perfect_of_divisible_coprime_of_isAlgClosed
import Theorems.hex_94.hex_1a.Thm_AlgebraicCurve_Pic0_exists_jacobianPack_of_isAlgClosed
import Theorems.hex_f5.hex_76.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_charP
import Theorems.hex_6f.hex_ce.Thm_AlgebraicCurve_Pic0_exists_nsmul_eq_of_jacobianPack_of_natCast_ne_zero
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero
import Theorems.hex_27.hex_22.Thm_AlgebraicCurve_Pic0_natCard_torsion_pow_eq_pow_two_mul_genusFF_mul_of_forall_pow_eq_self
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Theorems.hex_55.hex_b8.Thm_AlgebraicCurve_Pic0_nonempty_divisorialWeilPairingData_of_isAlgClosed
import Theorems.hex_cf.hex_36.Thm_AlgebraicCurve_Pic0_trace_pow_torsion_eq_of_pushforwardAlong
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_ce.hex_2e.Thm_AlgebraicCurve_essFiniteType_functionField
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_3a.hex_95.Thm_AlgebraicCurve_exists_finiteDimensional_isSeparable_adjoin_of_constantFieldExtension_of_isAlgClosed
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_0c.hex_be.Thm_AlgebraicCurve_finite_compl_of_isOpen
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_99.hex_ca.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
import Theorems.hex_d5.hex_b5.Thm_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
import Theorems.hex_2a.hex_07.Thm_AlgebraicCurve_isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_88.hex_38.Thm_AlgebraicGeometry_Etale_exists_opens_etale_isPullback_of_isClosedImmersion
import Theorems.hex_90.hex_96.Thm_AlgebraicGeometry_GeometricallyIrreducible_geometricallyConnected
import Theorems.hex_dd.hex_24.Thm_AlgebraicGeometry_IsProper_descendsAlong_surjective_inf_flat_inf_quasiCompact
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_3c.hex_4d.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_iso_pullback_germToFunctionField_eq_of_isAlgClosed
import Theorems.hex_09.hex_e5.Thm_AlgebraicGeometry_SmoothProperCurve_exists_curveModel_riemannRoch_of_isAlgClosed
import Theorems.hex_e9.hex_79.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
import Theorems.hex_51.hex_8a.Thm_AlgebraicGeometry_Smooth_isDomain_and_isIntegrallyClosed_stalk
import Theorems.hex_bc.hex_c7.Thm_AlgebraicGeometry_UniversallyInjective_of_forall_isAlgClosed_points_eq
import Theorems.hex_7f.hex_12.Thm_AlgebraicGeometry_exists_algHom_tensorProduct_functionField_pullback_injective_isFractionRing
import Theorems.hex_f9.hex_0b.Thm_AlgebraicGeometry_exists_comp_eq_of_isOpenImmersion_of_isProper_of_isDiscreteValuationRing_stalk
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation
import Theorems.hex_0d.hex_0e.Thm_AlgebraicGeometry_exists_frobenius_over_zmodp
import Theorems.hex_6f.hex_95.Thm_AlgebraicGeometry_exists_isClopen_preimage_eq_of_isProper_of_henselianLocalRing
import Theorems.hex_90.hex_09.Thm_AlgebraicGeometry_exists_isFinite_of_forall_isFinite_isPullback_of_isProper_of_isAdicComplete
import Theorems.hex_fd.hex_9e.Thm_AlgebraicGeometry_exists_ker_stalkMap_eq_span_and_maximalIdeal_eq_of_section_of_smoothOfRelativeDimension_one
import Theorems.hex_5e.hex_6b.Thm_AlgebraicGeometry_exists_section_comp_eq_of_smooth_of_henselianLocalRing
import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_0e.hex_c3.Thm_AlgebraicGeometry_finite_appTop_of_isProper_of_isNoetherianRing
import Theorems.hex_11.hex_18.Thm_AlgebraicGeometry_geometricallyConnected_of_isProper_of_flat_of_geometricallyReduced_of_geometricallyConnected_pullback_snd
import Theorems.hex_c1.hex_9d.Thm_AlgebraicGeometry_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_7c.hex_dc.Thm_AlgebraicGeometry_geometricallyIrreducible_iff_bijective_appTop_of_isProper_of_smooth
import Theorems.hex_38.hex_a3.Thm_AlgebraicGeometry_isAffine_of_isClosedImmersion_of_isNilpotent_ker
import Theorems.hex_ed.hex_3f.Thm_AlgebraicGeometry_isClosedImmersion_and_isProper_and_smooth_of_isPullback_specMap_of_surjective_of_isNilpotent_ker
import Theorems.hex_49.hex_44.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
import Theorems.hex_9b.hex_20.Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Theorems.hex_07.hex_d1.Thm_AlgebraicGeometry_isOpenImmersion_and_isClosedImmersion_of_comp_eq_id
import Theorems.hex_2d.hex_a5.Thm_AlgebraicGeometry_isOpenImmersion_of_etale_of_universallyInjective
import Theorems.hex_77.hex_46.Thm_AlgebraicGeometry_isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat
import Theorems.hex_a6.hex_0d.Thm_AlgebraicGeometry_isReduced_of_smooth_of_field
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_5b.hex_ed.Thm_WeilConjectures_CurveTrace_Godement_nativeGlobalDerivedCohomologyEquiv_pullbackCoefficient
import Theorems.hex_dd.hex_01.Thm_WeilConjectures_CurveTrace_Twist_rootCurveHfin_finite
import Theorems.hex_68.hex_9b.Thm_WeilConjectures_CurveTrace_Twist_rootCurveHfin_free
import Theorems.hex_83.hex_7f.Thm_WeilConjectures_CurveTrace_Twist_rootCurve_trace_H1
import Theorems.hex_da.hex_e2.Thm_WeilConjectures_CurveTrace_Twist_rootCurve_trace_H2
import Theorems.hex_2f.hex_4d.Thm_WeilConjectures_CurveTrace_Twist_rootModel_zero_outside
import Theorems.hex_a6.hex_28.Thm_WeilConjectures_CurveTrace_altTrace_eq_freeHomology_zero_one_two
import Theorems.hex_69.hex_79.Thm_WeilConjectures_CurveTrace_constantCurvePerfectAction_native_square
import Theorems.hex_d9.hex_d0.Thm_WeilConjectures_CurveTrace_moduleModelNativeHomologyIso_naturality
import Theorems.hex_1d.hex_8f.Thm_WeilConjectures_Etale_equiv0_pullbackH_cst
import Theorems.hex_13.hex_eb.Thm_WeilConjectures_Etale_exists_equiv0_eq_cst
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (A : Ab.{1})


lemma _root_.WeilConjectures.Etale.equiv₀_of {X : Scheme.{0}} {T : FiniteFields.Etale.SmallEtaleSite X} (hT : IsTerminal T)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (e : F.H 0) :
    Sheaf.H.equiv₀ F hT e = F.obj.map (terminal.from T).op (Sheaf.H.equiv₀ F terminalIsTerminal e) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
  rw [WeilConjectures.Etale.equiv₀_mk₀, WeilConjectures.Etale.equiv₀_mk₀, WeilConjectures.Etale.constAdj_homEquiv_of hT]
  rfl

variable {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)


theorem _root_.WeilConjectures.Etale.pullbackH_zero_eq {X : Scheme.{0}} [PreconnectedSpace X] (g : X ⟶ X) (e : (WeilConjectures.Etale.const X A).H 0) :
    WeilConjectures.Etale.pullbackH g A 0 e = e := by
  obtain ⟨a, ha⟩ := WeilConjectures.Etale.exists_equiv0_eq_cst A e
  apply (Sheaf.H.equiv₀ _ (WeilConjectures.Etale.termIsTerminal X)).injective
  rw [WeilConjectures.Etale.equiv0_pullbackH_cst A g e a ha, WeilConjectures.Etale.equiv₀_of (WeilConjectures.Etale.termIsTerminal X), ha, WeilConjectures.Etale.cst_map]

end WeilConjectures.Etale

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

theorem _root_.WeilConjectures.CurveTrace.constantCurvePerfect_support (q : ℤ) (hq : q < 0 ∨ 2 < q) :
    IsZero ((WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M).X q) :=
  (WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor n).map_isZero
    ((WeilConjectures.CurveTrace.constantCurveActionModel c n hn M).support q hq)

theorem _root_.WeilConjectures.CurveTrace.constantCurvePerfect_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.constantCurvePerfectComplex c n hn M) := by
  refine ⟨{0, 1, 2}, fun q hq => ?_⟩
  have hq' : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by simpa using hq
  exact ModuleCat.subsingleton_of_isZero (WeilConjectures.CurveTrace.constantCurvePerfect_support c n hn M q (by omega))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) {B : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  (a : (FiniteFields.Etale.smallEtalePullback f).obj A ⟶ B)

theorem _root_.WeilConjectures.CurveTrace.Godement.nativeGlobalDerivedCohomologyEquiv_constantPullback (C : Ab.{1}) (q : ℕ)
    (v : (DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).obj
      (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
        (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const Y C))))) :
    WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv (WeilConjectures.Etale.const X C) q
        ((DerivedCategory.Plus.homologyFunctor Ab.{1} (q : ℤ)).map
          (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f (WeilConjectures.Etale.const Y C) (WeilConjectures.Etale.constIso f C).hom) v) =
      WeilConjectures.Etale.pullbackH f C q (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv (WeilConjectures.Etale.const Y C) q v) := by
  rw [WeilConjectures.CurveTrace.Godement.nativeGlobalDerivedCohomologyEquiv_pullbackCoefficient]
  simp only [WeilConjectures.Etale.pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sheaf.H.map_apply,
    Ext.comp_assoc_of_third_deg_zero]

end WeilConjectures.CurveTrace.Godement

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section General

variable (Y : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable (P : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ)
  (i : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν))))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))

variable (φ : End P) (f : Y ⟶ Y) [IsIso f]
  (hf : DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f
      (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν)) (WeilConjectures.Etale.constIso f (WeilConjectures.Etale.Lam ℓ ν)).hom) ≫ i.hom = i.hom ≫
    DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ))

include hf in

theorem _root_.WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv_pullback (q : ℕ) (x : P.homology (q : ℤ)) :
    WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv Y ℓ ν P i q (homologyMap φ (q : ℤ) x) =
      WeilConjectures.Etale.pullbackH f (WeilConjectures.Etale.Lam ℓ ν) q (WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv Y ℓ ν P i q x) := by
  have h := WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality P i (DerivedCategory.Plus.ι.map
    (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν)) (WeilConjectures.Etale.constIso f (WeilConjectures.Etale.Lam ℓ ν)).hom)) φ hf
    (q : ℤ)
  have hv := ConcreteCategory.congr_hom h x
  have hn := congrArg (WeilConjectures.CurveTrace.CompactSupportModel.globalDerivedCohomologyEquiv (WeilConjectures.Etale.const Y (WeilConjectures.Etale.Lam ℓ ν)) q) hv
  exact hn.trans (WeilConjectures.CurveTrace.Godement.nativeGlobalDerivedCohomologyEquiv_constantPullback f (WeilConjectures.Etale.Lam ℓ ν) q _)

end General

section Curve

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

variable (P : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ)
  (i : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const C (WeilConjectures.Etale.Lam ℓ ν))))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))

include d i hℓp in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootModel_homology_free (q : ℤ) : Module.Free (ZMod (ℓ ^ (ν + 1))) (P.homology q) := by
  by_cases hq : q < 0
  · have := WeilConjectures.CurveTrace.Twist.rootModel_zero_outside p d ℓ hℓp ν P i q (Or.inl hq)
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have := WeilConjectures.CurveTrace.Twist.rootCurveHfin_free p d ℓ hℓp ν q
    exact Module.Free.of_equiv (WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q).symm

include d i hℓp in
theorem _root_.WeilConjectures.CurveTrace.Twist.rootModel_homology_finite (q : ℤ) : Module.Finite (ZMod (ℓ ^ (ν + 1))) (P.homology q) := by
  by_cases hq : q < 0
  · have := WeilConjectures.CurveTrace.Twist.rootModel_zero_outside p d ℓ hℓp ν P i q (Or.inl hq)
    infer_instance
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have := WeilConjectures.CurveTrace.Twist.rootCurveHfin_finite p d ℓ hℓp ν q
    exact Module.Finite.equiv (WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q).symm

end Curve

end WeilConjectures.CurveTrace.Twist

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e)

variable
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  (r : ℕ) (hr : 0 < r) (b : Aut C)
  (hb : b.hom ≫ d = d ≫ (WeilConjectures.CurveTrace.Twist.rootBaseAut (k := k) p e r).hom)

variable [CharP C.functionField p]

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

include d hℓp in

theorem _root_.WeilConjectures.CurveTrace.Twist.rootCurve_trace_H0 :
    LinearMap.trace (ZMod (ℓ ^ (ν + 1))) (WeilConjectures.Etale.Hfin ℓ C ν 0)
      ((WeilConjectures.Etale.pullbackFin ℓ b.hom ν 0).toZModLinearMap _) = 1 := by
  have hid : (WeilConjectures.Etale.pullbackFin ℓ b.hom ν 0).toZModLinearMap (ℓ ^ (ν + 1)) = LinearMap.id := by
    ext x
    exact WeilConjectures.Etale.pullbackH_zero_eq (WeilConjectures.Etale.Lam ℓ ν) b.hom x
  haveI : Fact (1 < ℓ ^ (ν + 1)) :=
    ⟨Nat.one_lt_pow (Nat.succ_ne_zero ν) (Fact.out : ℓ.Prime).one_lt⟩
  haveI := WeilConjectures.CurveTrace.Twist.rootCurveHfin_free p d ℓ hℓp ν 0
  haveI := WeilConjectures.CurveTrace.Twist.rootCurveHfin_finite p d ℓ hℓp ν 0
  rw [hid, LinearMap.trace_id,
    (WeilConjectures.CurveTrace.Twist.systemLevelLinearEquiv (WeilConjectures.CurveTrace.Twist.rootCurveSystems p d ℓ hℓp).S0 ν).finrank_eq,
    Module.finrank_fin_fun, Nat.cast_one]

include hb in
theorem _root_.solution
    (T : letI := WeilConjectures.Etale.ffAlg d
      Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)) →ₗ[ZMod (ℓ ^ (ν + 1))]
        Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)))
    (hT : letI := WeilConjectures.Etale.ffAlg d
       ∀ (D : Divisor.degZero (K := AlgebraicClosure k) (F := C.functionField))
        (hD : Pic0.mk D ∈ Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1))),
        ((T ⟨Pic0.mk D, hD⟩ : Pic0.torsion _ _ (ℓ ^ (ν + 1))) : Pic0 _ _) =
          Pic0.mk ⟨Divisor.pushforwardAlong (WeilConjectures.CurveTrace.Twist.rootCurveLin p e d r b hb)
            (WeilConjectures.CurveTrace.Twist.rootCurve_lin_isIntegral p e d r b hb) D,
            Divisor.pushforwardAlong_mem_degZero _ _ D.2⟩) :
    letI := WeilConjectures.Etale.ffAlg d
    letI : ∀ q : ℤ, Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.constantCurvePerfectComplex d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)).X q) := fun q =>
      haveI := WeilConjectures.CurveTrace.constantCurvePerfect_finite d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) q
      Module.Finite.of_finite
    letI : ∀ q : ℤ, Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.constantCurvePerfectComplex d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)).X q) := fun q =>
      WeilConjectures.CurveTrace.constantCurvePerfect_projective d _ _ _ q
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.constantCurvePerfectAction d (ℓ ^ (ν + 1))
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)
        (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) b.hom)) =
      1 + ((p ^ (e * r) : ℕ) : ZMod (ℓ ^ (ν + 1))) -
        LinearMap.trace (ZMod (ℓ ^ (ν + 1))) _ T := by
  letI := WeilConjectures.Etale.ffAlg d
  let N := ℓ ^ (ν + 1)
  let hN := WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν
  let A := WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν
  let P := WeilConjectures.CurveTrace.constantCurvePerfectComplex d N hN A
  letI : ∀ q : ℤ, Module.Finite (ZMod N) (P.X q) := fun q =>
    haveI := WeilConjectures.CurveTrace.constantCurvePerfect_finite d N hN A q
    Module.Finite.of_finite
  letI : ∀ q : ℤ, Module.Projective (ZMod N) (P.X q) := fun q =>
    WeilConjectures.CurveTrace.constantCurvePerfect_projective d _ _ _ q
  let i := WeilConjectures.CurveTrace.constantCurvePerfectDerivedIso d N hN A
  let φ := WeilConjectures.CurveTrace.constantCurvePerfectAction d N hN A b.hom
  have hf := WeilConjectures.CurveTrace.constantCurvePerfectAction_native_square d N hN A b.hom
  haveI : ∀ q : ℤ, Module.Free (ZMod N) (P.homology q) := WeilConjectures.CurveTrace.Twist.rootModel_homology_free p d ℓ hℓp ν P i
  haveI : ∀ q : ℤ, Module.Finite (ZMod N) (P.homology q) :=
    WeilConjectures.CurveTrace.Twist.rootModel_homology_finite p d ℓ hℓp ν P i
  have htr : ∀ q : ℕ, LinearMap.trace (ZMod N) (P.homology (q : ℤ)) (homologyMap φ (q : ℤ)).hom =
      LinearMap.trace (ZMod N) (WeilConjectures.Etale.Hfin ℓ C ν q) ((WeilConjectures.Etale.pullbackFin ℓ b.hom ν q).toZModLinearMap _) := by
    intro q
    rw [← LinearMap.trace_conj' _ (WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q)]
    congr 1
    apply LinearMap.ext
    intro x
    change WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q (homologyMap φ (q : ℤ)
      ((WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv C ℓ ν P i q).symm x)) = _
    rw [WeilConjectures.CurveTrace.Twist.rootModelCohomologyEquiv_pullback C ℓ ν P i φ b.hom hf q, LinearEquiv.apply_symm_apply]
    rfl
  rw [WeilConjectures.CurveTrace.altTrace_eq_freeHomology_zero_one_two P (WeilConjectures.CurveTrace.constantCurvePerfect_bounded d N hN A) φ
    (fun q hq => WeilConjectures.CurveTrace.Twist.rootModel_zero_outside p d ℓ hℓp ν P i q hq)]
  rw [show LinearMap.trace (ZMod N) (P.homology 0) (homologyMap φ 0).hom = _ from htr 0,
    show LinearMap.trace (ZMod N) (P.homology 1) (homologyMap φ 1).hom = _ from htr 1,
    show LinearMap.trace (ZMod N) (P.homology 2) (homologyMap φ 2).hom = _ from htr 2,
    WeilConjectures.CurveTrace.Twist.rootCurve_trace_H0 p d b ℓ hℓp ν, WeilConjectures.CurveTrace.Twist.rootCurve_trace_H2 p e d r b hb ℓ hℓp ν,
    WeilConjectures.CurveTrace.Twist.rootCurve_trace_H1 p e d r b hb ℓ hℓp ν T hT]
  ring

section Assembly

end Assembly

end WeilConjectures.CurveTrace.Twist

end

end
