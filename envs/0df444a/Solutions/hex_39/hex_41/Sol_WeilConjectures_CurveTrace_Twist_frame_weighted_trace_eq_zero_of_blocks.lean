-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.frame_weighted_trace_eq_zero_of_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:58:03.311053+00:00
-- url     : https://prove2.me/submissions/28f12b93-1b2c-40bb-8099-6be6f0e6b506

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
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
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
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
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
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
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.NoncommRing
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
import Definitions.hex_14.hex_07.Def_WeilConjectures_CurveTrace_PerfectConstantCurveExcisionCone
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_40.hex_4f.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrame
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_fe.hex_39.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameNativeWeighted
import Definitions.hex_98.hex_f6.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameOriginalComplex
import Definitions.hex_52.hex_db.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameScalarComplex
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_2d.hex_cb.Def_WeilConjectures_CurveTrace_PerfectShiftedComplex
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_e0.hex_85.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionCone
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_48.hex_7c.Def_WeilConjectures_CurveTrace_TraceCurveMixedComponentAutomorphism
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_b6.hex_b0.Def_WeilConjectures_CurveTrace_TwistRootFrameBlocks
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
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
import Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular
import Theorems.hex_6b.hex_4d.Thm_WeilConjectures_CurveTrace_Twist_frame_homology_blocks
import Theorems.hex_5e.hex_7d.Thm_WeilConjectures_CurveTrace_Twist_openCocone_homology_finite_projective
import Theorems.hex_15.hex_29.Thm_WeilConjectures_CurveTrace_altTrace_eq_projectiveHomology
import Theorems.hex_56.hex_54.Thm_WeilConjectures_CurveTrace_hsTrace_eq_sum_diagonal_blocks
import Theorems.hex_b5.hex_d9.Thm_WeilConjectures_CurveTrace_mappingCone_isBounded
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.scalarComplexModule
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.scalarComplexTower
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeFiniteBoundary
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksBoundaryFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksComponentIntegral
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksComponentNonempty
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksLevelNeZero
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksSmooth
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksBoundaryFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksComponentNonempty
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksLevelNeZero
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksOpenFinite
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksOpenProjective
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksQuasiCompact
attribute [local instance] WeilConjectures.CurveTrace.Twist.frameBlocksSmooth
attribute [local instance] WeilConjectures.CurveTrace.boundaryConeProperFinite
attribute [local instance] WeilConjectures.CurveTrace.boundaryConeProperProjective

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

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)
  (n : ℕ) (hF : n • 𝟙 F = 0) (M : ModuleCat.{1} (ZMod n))
  (i : F ≅ WeilConjectures.Etale.const Z (AddCommGrpCat.of M))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

theorem _root_.WeilConjectures.CurveTrace.finitePointModuleModel_support (q : ℤ) (hq : q ≠ 0) :
    IsZero ((WeilConjectures.CurveTrace.finitePointModuleModel F n hF).X q) :=
  isZero_single_obj_X (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.finitePointSectionsModule F n hF) q hq

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex CochainComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [IsFinite (i ≫ c)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

theorem _root_.WeilConjectures.CurveTrace.constantCurveBoundaryCone_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.constantCurveBoundaryCone i c n hn M) := by
  have hB : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.finitePointModuleModel (WeilConjectures.Etale.const Z (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M Z)) := by
    refine ⟨{0}, fun q hq => ?_⟩
    exact ModuleCat.subsingleton_of_isZero
      (WeilConjectures.CurveTrace.finitePointModuleModel_support _ n _ q (by simpa only [Finset.mem_singleton] using hq))
  exact WeilConjectures.CurveTrace.mappingCone_isBounded (WeilConjectures.CurveTrace.constantCurveBoundaryMap i c n M hn)
    (WeilConjectures.CurveTrace.constantCurvePerfect_bounded c n hn M) hB

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ) (s : ℤ)

theorem _root_.WeilConjectures.CurveTrace.shiftedComplex_bounded (hC : WeilConjectures.CurveTrace.IsBounded C) : WeilConjectures.CurveTrace.IsBounded (C⟦s⟧) := by
  classical
  obtain ⟨S, hS⟩ := hC
  refine ⟨S.image (fun r => r - s), fun q hq => ?_⟩
  have hqs : q + s ∉ S := by
    intro h
    exact hq (Finset.mem_image.mpr ⟨q + s, h, by omega⟩)
  have := hS (q + s) hqs
  exact (WeilConjectures.CurveTrace.shiftedModuleXEquiv C s q).toEquiv.subsingleton

end WeilConjectures.CurveTrace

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

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [IsFinite (i ≫ c)] (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

theorem _root_.WeilConjectures.CurveTrace.constantOpenCocone_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.constantOpenCocone i c n hn M) :=
  WeilConjectures.CurveTrace.shiftedComplex_bounded (WeilConjectures.CurveTrace.constantCurveBoundaryCone i c n hn M) (-1)
    (WeilConjectures.CurveTrace.constantCurveBoundaryCone_bounded i c n hn M)

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support (i : ℤ) (hi : i < 0 ∨ 2 < i) :
    IsZero ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.2.2.2 i hi

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn) := by
  refine ⟨{0, 1, 2}, fun i hi => ?_⟩
  exact ModuleCat.subsingleton_of_isZero (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_support c U R n hn i (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    omega))

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

end WeilConjectures.CurveTrace.FrameShriek

end

end

section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.CurveTrace.IntegralFrameTrace

variable (k A : Type) [CommRing k] [Ring A] [Algebra k A]

theorem _root_.WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex_bounded (C : CochainComplex (ModuleCat.{1} Aᵐᵒᵖ) ℤ)
    (hC : WeilConjectures.CurveTrace.IsBounded C) : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex k A C) := by
  obtain ⟨S, hS⟩ := hC
  exact ⟨S, fun q hq => hS q hq⟩

end WeilConjectures.CurveTrace.IntegralFrameTrace

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalMixedTrace

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
  WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

attribute [instance] WeilConjectures.CurveTrace.Twist.ComponentCompactification.integral WeilConjectures.CurveTrace.Twist.ComponentCompactification.proper
  WeilConjectures.CurveTrace.Twist.ComponentCompactification.smooth WeilConjectures.CurveTrace.Twist.ComponentCompactification.openImm WeilConjectures.CurveTrace.Twist.ComponentCompactification.finite

variable (e : ℕ) (he : Nat.card k = p ^ e)

variable (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)


theorem _root_.WeilConjectures.CurveTrace.Twist.component_open_homology_finite_projective
    (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) (q : ℤ) :
    Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q) ∧
      Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q) :=
  WeilConjectures.CurveTrace.Twist.openCocone_homology_finite_projective p (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j ℓ ν hℓp q

end WeilConjectures.CurveTrace.Twist

end

end

section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.IntegralFrameTrace

open WeilConjectures.CurveTrace.Trace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalMixedTrace

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedFinite WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedProjective
  WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFree WeilConjectures.CurveTrace.IntegralFrameTrace.nativeWeightedRegularFinite
  WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightFinite WeilConjectures.CurveTrace.IntegralFrameTrace.originalComplexRightProjective

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (frameComponentNative
  descendedPerfectComponentNativeIso Index enumeration)

variable (e : ℕ) (he : Nat.card k = p ^ e) (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

theorem _root_.solution (hm : ((ℓ ^ (ν + 1) : ℕ) : k) ≠ 0)
    (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ)
    (hY : ∀ s (hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s),
      WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
          (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
          (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
          (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
          (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν))) = 0) :
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r)) = 0 := by
  classical
  haveI := WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFiniteComponents (U.ι ≫ c) R
  letI : Fintype (_root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))) :=
    Fintype.ofFinite _
  choose j pr hid hoff hdiag using fun q => WeilConjectures.CurveTrace.Twist.frame_homology_blocks c U R p e he ℓ ν hℓp hm g r q
  letI : ∀ s q, Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q) :=
    fun s q => (WeilConjectures.CurveTrace.Twist.component_open_homology_finite_projective c U R p ℓ ν hℓp s q).1
  letI : ∀ s q, Module.Projective (ZMod (ℓ ^ (ν + 1)))
      ((WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q) :=
    fun s q => (WeilConjectures.CurveTrace.Twist.component_open_homology_finite_projective c U R p ℓ ν hℓp s q).2
  have hPhom : ∀ q, Module.Finite (ZMod (ℓ ^ (ν + 1)))
      ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) ∧
      Module.Projective (ZMod (ℓ ^ (ν + 1)))
        ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) := by
    intro q
    let B := fun s => (WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q
    let u : (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q →ₗ[ZMod (ℓ ^ (ν + 1))]
        (DirectSum _ fun s => B s) :=
      ∑ s, (DirectSum.lof (ZMod (ℓ ^ (ν + 1))) _ (fun s => B s) s).comp (pr q s)
    let v : (DirectSum _ fun s => B s) →ₗ[ZMod (ℓ ^ (ν + 1))]
        (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q :=
      DirectSum.toModule (ZMod (ℓ ^ (ν + 1))) _ _ (fun s => j q s)
    have hvu : v.comp u = LinearMap.id := by
      rw [← hid q]
      ext x
      simp only [u, v, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.toModule_lof]
      rfl
    refine ⟨Module.Finite.of_surjective v (fun x => ⟨u x, congrArg (fun f => f x) hvu⟩),
      Module.Projective.of_split u v hvu⟩
  letI : ∀ q, Module.Finite (ZMod (ℓ ^ (ν + 1)))
      ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) := fun q => (hPhom q).1
  letI : ∀ q, Module.Projective (ZMod (ℓ ^ (ν + 1)))
      ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) := fun q => (hPhom q).2
  have hPb : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm) :=
    WeilConjectures.CurveTrace.IntegralFrameTrace.rightScalarComplex_bounded _ _ _ (WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_bounded c U R _ hm)
  rw [WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology _ hPb]
  have hterm : ∀ q, WeilConjectures.CurveTrace.hsTrace (homologyMap (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r) q).hom =
      ∑ s, WeilConjectures.CurveTrace.hsTrace (((pr q s).comp
        (homologyMap (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r) q).hom).comp (j q s)) :=
    fun q => WeilConjectures.CurveTrace.hsTrace_eq_sum_diagonal_blocks (fun s => (WeilConjectures.CurveTrace.Twist.componentCocone c U R p ℓ ν hℓp s).homology q)
      (j q) (pr q) (hid q) _
  simp_rw [hterm, Finset.smul_sum]
  obtain ⟨S, hS⟩ := hPb
  rw [finsum_sum_comm]
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : WeilConjectures.CurveTrace.ParallelComponents.componentPermutation (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedAut (U.ι ≫ c) R p g.toAdd r) s = s
    · have hc : (∑ᶠ q : ℤ, (q.negOnePow : ℤ) • WeilConjectures.CurveTrace.hsTrace (((pr q s).comp
          (homologyMap (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r) q).hom).comp (j q s))) =
          WeilConjectures.CurveTrace.altTrace (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).d
          (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j
          (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.frameMixedComponentAut (U.ι ≫ c) R p g.toAdd r s hs)
          (WeilConjectures.CurveTrace.Twist.componentReturn c U R p e he g.toAdd r s hs) (WeilConjectures.CurveTrace.Twist.componentReturn_open c U R p e he _ r s hs)
          (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)) := by
        rw [WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology _ (WeilConjectures.CurveTrace.constantOpenCocone_bounded _ _ _ _ _)]
        apply finsum_congr
        intro q
        rw [hdiag q s hs]
      rw [hc]
      exact hY s hs
    · have hz : ∀ q : ℤ, (q.negOnePow : ℤ) • WeilConjectures.CurveTrace.hsTrace (((pr q s).comp
          (homologyMap (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r) q).hom).comp (j q s)) = 0 :=
        fun q => by rw [hoff q s hs, WeilConjectures.CurveTrace.hsTrace_zero, smul_zero]
      simp only [hz, finsum_zero, map_zero]
  · intro s _
    refine (S.finite_toSet.subset fun q hq => ?_)
    by_contra hqS
    apply hq
    haveI : Subsingleton ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).sc q).X₂ := hS q hqS
    haveI : Subsingleton ((WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedComplex c U R (ℓ ^ (ν + 1)) hm).homology q) :=
      ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _
        (ModuleCat.isZero_of_subsingleton _))
    have h0 : ((pr q s).comp
        (homologyMap (WeilConjectures.CurveTrace.IntegralFrameTrace.frameWeightedOperator c U R (ℓ ^ (ν + 1)) hm p g r) q).hom).comp (j q s) = 0 := by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [Subsingleton.elim (j q s x) 0, map_zero, map_zero]
    simp only [h0, WeilConjectures.CurveTrace.hsTrace_zero, smul_zero]

end WeilConjectures.CurveTrace.Twist

end

end
