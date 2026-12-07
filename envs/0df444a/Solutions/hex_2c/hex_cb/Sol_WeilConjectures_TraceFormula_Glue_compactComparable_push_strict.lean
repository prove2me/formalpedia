-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.compactComparable_push_strict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T17:56:48.892573+00:00
-- url     : https://prove2.me/submissions/13ca0035-4019-42a0-93f5-5db752fdd694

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
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.CochainComplexPlus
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
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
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
import Mathlib.Algebra.Homology.TotalComplexShift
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
import Mathlib.CategoryTheory.CommSq
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Cones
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
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.QuotSMulTop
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
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_37.hex_9c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeAcyclicUnit
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_19.hex_0e.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeOriginalComparison
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_1b.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSheafTotal
import Definitions.hex_6f.hex_e5.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeTotalAcyclic
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
import Definitions.hex_70.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBounds
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_96.hex_46.Def_WeilConjectures_CurveTrace_PerfectGodementFamily
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_c0.hex_2d.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiniteDiagonal
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_fc.hex_0b.Def_WeilConjectures_CurveTrace_TraceCompactFrobeniusTransport
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_b0.hex_5e.Def_WeilConjectures_CurveTrace_TraceDerivedSectionsPullback
import Definitions.hex_23.hex_30.Def_WeilConjectures_CurveTrace_TraceFrobeniusCompactAction
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_db.hex_52.Def_WeilConjectures_CurveTrace_TracePullbackHomotopyPlus
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_8d.hex_ac.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishPushData
import Definitions.hex_9d.hex_99.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishPushThetaData
import Definitions.hex_b4.hex_67.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishSchemaNative
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_17.hex_54.Thm_Algebra_IsStandardEtale_exists_isStandardEtale_tensorProduct_algEquiv_of_surjective
import Theorems.hex_6d.hex_62.Thm_Algebra_Smooth_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain
import Theorems.hex_9c.hex_48.Thm_Algebra_Smooth_of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField
import Theorems.hex_eb.hex_74.Thm_Algebra_isReduced_tensorProduct_of_perfectField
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
import Theorems.hex_b0.hex_c3.Thm_AlgebraicGeometry_ProjSpace_isPullback_map
import Theorems.hex_16.hex_2e.Thm_AlgebraicGeometry_Scheme_Hom_exists_comp_eq_of_isIntegralHom_of_surjective
import Theorems.hex_e1.hex_f5.Thm_AlgebraicGeometry_Scheme_Modules_exists_projPresentation_of_iSup_eq_top
import Theorems.hex_d4.hex_8c.Thm_AlgebraicGeometry_Scheme_Pullback_isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed
import Theorems.hex_a3.hex_31.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_topologicalKrullDim_preimage_singleton_eq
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
import Theorems.hex_15.hex_fb.Thm_AlgebraicGeometry_exists_isClosedImmersion_projSpace_pullback_of_isClosedImmersion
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
import Theorems.hex_62.hex_ae.Thm_FamousTheorems_four_lemma_7b
import Theorems.hex_de.hex_98.Thm_FiniteFields_zetaFunction_integral_presentation
import Theorems.hex_4d.hex_95.Thm_HenselianLocalRing_existsUnique_isRoot_map_residue_eq_of_isRoot_of_derivative_ne_zero
import Theorems.hex_b6.hex_2e.Thm_HenselianLocalRing_exists_algHom_lift_of_isSmoothAt
import Theorems.hex_9a.hex_74.Thm_IsIntegralClosure_finite_of_finiteType
import Theorems.hex_e2.hex_04.Thm_LinearIndependent_exists_det_submatrix_ne_zero
import Theorems.hex_1a.hex_3b.Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient
import Theorems.hex_3f.hex_d2.Thm_Module_Flat_exists_fg_subalgebra_flat_tensorProduct
import Theorems.hex_a5.hex_a9.Thm_Module_Flat_isOpen_setOf_flat_localization_atPrime
import Theorems.hex_7c.hex_2c.Thm_Module_Flat_of_forall_flat_quotient_pow_tensor_of_map_le_jacobson
import Theorems.hex_09.hex_9c.Thm_Module_exists_projective_complex_quasiIso_of_flat_complex
import Theorems.hex_52.hex_4d.Thm_Module_quasiIso_baseChange_of_quasiIso_of_flat
import Theorems.hex_60.hex_8a.Thm_MvPolynomial_exists_isStandardSmooth_algHom_isUnit_det_pderiv_basis_kaehlerDifferential
import Theorems.hex_57.hex_49.Thm_MvPolynomial_isStandardSmoothOfRelativeDimension_natCard
import Theorems.hex_d8.hex_2e.Thm_MvPowerSeries_isAdicComplete_maximalIdeal
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero
import Theorems.hex_bb.hex_11.Thm_NeronModelInfra_finite_schemeHomOver_of_quasiCompact_of_locallyOfFiniteType_of_finite_field
import Theorems.hex_0d.hex_cd.Thm_WeilConjectures_CurveTrace_Trace_ambient_frobenius_transport
import Theorems.hex_ef.hex_85.Thm_WeilConjectures_CurveTrace_Trace_totalModel_hb
import Theorems.hex_28.hex_89.Thm_WeilConjectures_CurveTrace_Trace_totalPullNative_unitCompat
import Theorems.hex_95.hex_41.Thm_WeilConjectures_TraceFormula_Glue_FinishSchema_native_sections
import Theorems.hex_d9.hex_2f.Thm_WeilConjectures_TraceFormula_Glue_exists_pushedTotal_descent
import Theorems.hex_69.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_pushFamily_extAcyclic
import Theorems.hex_74.hex_7c.Thm_WeilConjectures_TraceFormula_Glue_pushedTotal_pull_unit_isIso
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.Trace.end_pow_comm {C : Type*} [Category C] {A B : C} (e : A ⟶ B) (f : End A) (g : End B)
    (h : f ≫ e = e ≫ g) (r : ℕ) : (f ^ r : End A) ≫ e = e ≫ (g ^ r : End B) := by
  induction r with
  | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
  | succ r ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, Category.assoc, h, ← Category.assoc, ih,
      Category.assoc]

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

end OnComplexGeneric

section TotalPull

variable {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

end TotalPull

section FrobTotal

open CategoryTheory.Abelian


theorem _root_.WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n (inv (WeilConjectures.Etale.tauSigma p c))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).obj
            ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j))).obj
              (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom c) n).map (WeilConjectures.CurveTrace.Trace.totalFrobBeta n p c j P m) := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius, WeilConjectures.CurveTrace.CompactFrobenius.compactActionFromCoefficient,
    WeilConjectures.CurveTrace.CompactFrobenius.nativeCompactSectionsPullbackIso, WeilConjectures.CurveTrace.Trace.totalFrobBeta, WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.map_comp, Functor.comp_map, Iso.app_hom, Iso.symm_hom]

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Action

variable {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : End X) [IsIso f]
  (q : End U) [IsIso q] (H : IsPullback q j j f)


theorem _root_.WeilConjectures.CurveTrace.Trace.compactActionFromCoefficient_eq (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n))
    (a : (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n q)).obj K ≅ K) :
    WeilConjectures.CurveTrace.CompactFrobenius.compactActionFromCoefficient n j f q H K a =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n f).hom.app ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus j n).obj K) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections X n).map (WeilConjectures.CurveTrace.Trace.shriekCoefficientIso n j f q H K a).hom := by
  simp only [WeilConjectures.CurveTrace.CompactFrobenius.compactActionFromCoefficient, WeilConjectures.CurveTrace.CompactFrobenius.nativeCompactSectionsPullbackIso, WeilConjectures.CurveTrace.Trace.shriekCoefficientIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.mapIso_hom, Iso.app_hom, Functor.map_comp]
  all_goals rfl

variable {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ X) [IsOpenImmersion j₂] (q₂ : End U₂) [IsIso q₂]
  (H₂ : IsPullback q₂ j₂ j₂ f)

end Action

section ShriekComp

variable {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (k : X ⟶ Y) [IsOpenImmersion k]

end ShriekComp

section Compact

variable {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]


theorem _root_.WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq_descent (L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) :
    WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p c j L =
      (WeilConjectures.CurveTrace.CompactFrobenius.nativeDerivedSectionsPullbackIso n (inv (WeilConjectures.Etale.tauSigma p c))).hom.app
          ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).obj
            ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).obj L)) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedGlobalSections (WeilConjectures.Etale.geom c) n).map (WeilConjectures.CurveTrace.Trace.compactShriekFrobeniusIso n p c j L).hom :=
  WeilConjectures.CurveTrace.Trace.compactActionFromCoefficient_eq n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) (inv (WeilConjectures.Etale.tauSigma p c))
    (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius p c j).hom (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricFrobenius_cartesian p c j) _
    ((WeilConjectures.CurveTrace.CompactFrobenius.compactCoefficientFrobeniusPlusIso n p c j).app L)

section OpenMap

end OpenMap

end Compact

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open CategoryTheory.Abelian WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.CoefficientComplex WeilConjectures.CurveTrace.Godement WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} (g : X ⟶ Y)


theorem _root_.WeilConjectures.TraceFormula.Glue.push_step_extAcyclic (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf Y) ((FiniteFields.Etale.smallEtalePushforward g).obj ((WeilConjectures.CurveTrace.Godement.step X).obj F)) := by
  have e : (WeilConjectures.CurveTrace.Godement.step X).obj F = (WeilConjectures.CurveTrace.Godement.familySkyscrapers X).obj ((WeilConjectures.CurveTrace.Godement.fibres X).obj F) := rfl
  rw [e]
  exact WeilConjectures.TraceFormula.Glue.pushFamily_extAcyclic g ((WeilConjectures.CurveTrace.Godement.fibres X).obj F)


theorem _root_.WeilConjectures.TraceFormula.Glue.push_complex_acyclic (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (q : ℕ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf Y)
      ((FiniteFields.Etale.smallEtalePushforward g).obj ((WeilConjectures.CurveTrace.Godement.Normalized.complex X F).X q)) := by
  have e : (WeilConjectures.CurveTrace.Godement.Normalized.complex X F).X q = (WeilConjectures.CurveTrace.Godement.step X).obj ((WeilConjectures.CurveTrace.Godement.quotientIter X q).obj F) := rfl
  rw [e]
  exact WeilConjectures.TraceFormula.Glue.push_step_extAcyclic g _

set_option maxHeartbeats 400000 in

theorem _root_.WeilConjectures.TraceFormula.Glue.push_extended_acyclic (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (q : ℤ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf Y)
      ((FiniteFields.Etale.smallEtalePushforward g).obj ((WeilConjectures.CurveTrace.Godement.Normalized.extended X F).X q)) := by
  cases q with
  | ofNat q =>
    exact (WeilConjectures.TraceFormula.Glue.push_complex_acyclic g F q).of_iso
      ((FiniteFields.Etale.smallEtalePushforward g).mapIso
        ((WeilConjectures.CurveTrace.Godement.Normalized.complex X F).extendXIso ComplexShape.embeddingUpNat (by simp)).symm)
  | negSucc q =>
    exact CategoryTheory.Abelian.IsExtAcyclic.of_isZero ((FiniteFields.Etale.smallEtalePushforward g).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (WeilConjectures.CurveTrace.Godement.Normalized.extended X F) 0 _ (by omega)))


theorem _root_.WeilConjectures.TraceFormula.Glue.push_sheafTotalResolution_acyclic
    (K : CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a] (q : ℤ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf Y)
      ((FiniteFields.Etale.smallEtalePushforward g).obj ((WeilConjectures.CurveTrace.CoefficientComplex.sheafTotalResolution X K).X q)) := by
  let B := (WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplexFunctor X).obj K
  have h (d : WeilConjectures.CurveTrace.CoefficientComplex.ActiveDiagonal a 0 q) :
      CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf Y)
        ((FiniteFields.Etale.smallEtalePushforward g).obj (WeilConjectures.CurveTrace.CoefficientComplex.activeDiagonalFamily B a 0 q d)) :=
    WeilConjectures.TraceFormula.Glue.push_extended_acyclic g (K.X d.val.1) d.val.2
  exact (WeilConjectures.CurveTrace.CoefficientComplex.gammaAcyclic_finiteBiproduct Y _ h).of_iso
    ((FiniteFields.Etale.smallEtalePushforward g).mapIso (WeilConjectures.CurveTrace.CoefficientComplex.totalFiniteDiagonalIso B a 0 q (WeilConjectures.CurveTrace.CoefficientComplex.sheafBicomplex_vanish X K a)) ≪≫
      (FiniteFields.Etale.smallEtalePushforward g).mapBiproduct _).symm


theorem _root_.WeilConjectures.TraceFormula.Glue.push_nativeSheafTotal_acyclic (n : ℕ) (K : WeilConjectures.CurveTrace.CoefficientComplex.Category X n) (a : ℤ)
    [K.obj.IsStrictlyGE a] (q : ℤ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf Y)
      ((FiniteFields.Etale.smallEtalePushforward g).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSheafTotal X n K).X q))) :=
  (WeilConjectures.TraceFormula.Glue.push_sheafTotalResolution_acyclic g K.obj a q).of_iso
    ((FiniteFields.Etale.smallEtalePushforward g).mapIso
      (HomologicalComplex.Hom.isoApp (WeilConjectures.CurveTrace.CoefficientComplex.nativeSheafTotalForgetIso X n K) q)).symm

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Push

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X Y : Scheme.{0}} (cY : Y ⟶ Spec (.of κ)) (g : X ⟶ Y)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.TraceFormula.Glue.pushedTotal_terms_acyclic (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
    (q : ℤ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf (WeilConjectures.Etale.geom cY))
      ((FiniteFields.Etale.smallEtalePushforward (WeilConjectures.TraceFormula.Glue.pushGeomMap cY g)).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom (g ≫ cY)) n).obj
        ((WeilConjectures.CurveTrace.Trace.totalResolutionPlus n (g ≫ cY) (𝟙 X) P m).obj.X q))) := by
  exact WeilConjectures.TraceFormula.Glue.push_nativeSheafTotal_acyclic (WeilConjectures.TraceFormula.Glue.pushGeomMap cY g) n _ m q


theorem _root_.WeilConjectures.TraceFormula.Glue.pushedTotal_unit_isIso (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom cY) n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.TraceFormula.Glue.pushedTotal n cY g P m))) := by
  have : (WeilConjectures.TraceFormula.Glue.pushedTotal n cY g P m).obj.IsStrictlyGE m := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n (WeilConjectures.TraceFormula.Glue.pushGeomMap cY g)).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n (g ≫ cY) (𝟙 X) P m).obj m q hq)
  refine WeilConjectures.CurveTrace.CoefficientComplex.nativeSections_unit_isIso_of_underlying_acyclic (WeilConjectures.Etale.geom cY) n _ m fun q => ?_
  exact WeilConjectures.CurveTrace.Trace.isExtAcyclic_of_iso ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n (WeilConjectures.TraceFormula.Glue.pushGeomMap cY g)).app _).symm
    (WeilConjectures.TraceFormula.Glue.pushedTotal_terms_acyclic n cY g P m q)

end Push

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option autoImplicit false

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Glue.FinishSchema

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {Y : Scheme.{0}} (σ : Y ⟶ Y) [IsIso σ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.FinishSchema.coefficientDescent_cancel (T : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n))
    (θ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n σ).mapCochainComplexPlus.obj T ⟶ T) :
    (WeilConjectures.CurveTrace.CompactFrobenius.pullbackPlusHomotopyIso n σ).hom.app ((HomotopyCategory.Plus.quotient _).obj T) ≫
      ((WeilConjectures.CurveTrace.CompactFrobenius.pullbackPlusHomotopyIso n σ).inv.app ((HomotopyCategory.Plus.quotient _).obj T) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map θ)) =
    DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map θ) := by
  simp only [Iso.hom_inv_id_app_assoc]

end WeilConjectures.TraceFormula.Glue.FinishSchema

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Push

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X Y : Scheme.{0}} (cY : Y ⟶ Spec (.of κ)) (g : X ⟶ Y)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

set_option maxHeartbeats 400000 in
theorem _root_.solution [IsProper g] (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n (g ≫ cY) (𝟙 X) (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) ≅
        WeilConjectures.CurveTrace.Trace.compactSections n cY (𝟙 Y) ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)),
      ∀ r, WeilConjectures.CurveTrace.Trace.compactFrobenius n p (g ≫ cY) (𝟙 X) (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) r ≫
          e.hom =
        e.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p cY (𝟙 Y) ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) r := by
  have := WeilConjectures.TraceFormula.Glue.pushedTotal_unit_isIso n cY g P m
  have := WeilConjectures.TraceFormula.Glue.pushedTotal_pull_unit_isIso n p cY g P m
  obtain ⟨rY, hrY⟩ := WeilConjectures.TraceFormula.Glue.exists_pushedTotal_descent n p cY g P m
  let θ := WeilConjectures.TraceFormula.Glue.pushTheta n p cY g P m
  have hΨ := WeilConjectures.TraceFormula.Glue.FinishSchema.native_sections n p cY g P m
  have hb := congrArg (fun f =>
    (WeilConjectures.CurveTrace.CompactFrobenius.pullbackPlusHomotopyIso n (inv (WeilConjectures.Etale.tauSigma p cY))).hom.app
      ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.TraceFormula.Glue.pushedTotal n cY g P m)) ≫ f) hrY
  change _ =
    (WeilConjectures.CurveTrace.CompactFrobenius.pullbackPlusHomotopyIso n (inv (WeilConjectures.Etale.tauSigma p cY))).hom.app
      ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.TraceFormula.Glue.pushedTotal n cY g P m)) ≫
      ((WeilConjectures.CurveTrace.CompactFrobenius.pullbackPlusHomotopyIso n (inv (WeilConjectures.Etale.tauSigma p cY))).inv.app
        ((HomotopyCategory.Plus.quotient _).obj (WeilConjectures.TraceFormula.Glue.pushedTotal n cY g P m)) ≫
        DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient _).map θ)) at hb
  rw [WeilConjectures.TraceFormula.Glue.FinishSchema.coefficientDescent_cancel n (inv (WeilConjectures.Etale.tauSigma p cY))
    (WeilConjectures.TraceFormula.Glue.pushedTotal n cY g P m) θ] at hb
  have hE := WeilConjectures.CurveTrace.Trace.ambient_frobenius_transport n (inv (WeilConjectures.Etale.tauSigma p cY)) (inv (WeilConjectures.Etale.tauSigma p (g ≫ cY)))
    rY (WeilConjectures.CurveTrace.Trace.totalResolutionIso n (g ≫ cY) (𝟙 X) P m) θ (WeilConjectures.CurveTrace.Trace.totalPullNative n p (g ≫ cY) (𝟙 X) P m)
    _ _ hb (WeilConjectures.CurveTrace.Trace.totalModel_hb n p (g ≫ cY) (𝟙 X) P m _
      (WeilConjectures.CurveTrace.Trace.totalPullNative_unitCompat n p (g ≫ cY) (𝟙 X) P m))
    (WeilConjectures.CurveTrace.Trace.pushedSectionsPlusIso n (WeilConjectures.TraceFormula.Glue.pushGeomMap cY g) (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n (g ≫ cY) (𝟙 X) P m)) hΨ
  rw [← WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq_descent, ← WeilConjectures.CurveTrace.Trace.nativeOriginalCompactFrobenius_eq] at hE
  set E := WeilConjectures.CurveTrace.Trace.ambientIso n rY (WeilConjectures.CurveTrace.Trace.totalResolutionIso n (g ≫ cY) (𝟙 X) P m)
    (WeilConjectures.CurveTrace.Trace.pushedSectionsPlusIso n (WeilConjectures.TraceFormula.Glue.pushGeomMap cY g) (WeilConjectures.CurveTrace.Trace.totalResolutionPlus n (g ≫ cY) (𝟙 X) P m))
  have hE' : WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p (g ≫ cY) (𝟙 X)
        (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩) ≫ E.inv =
      E.inv ≫ WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius n p cY (𝟙 Y)
        ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) := by
    have h' := congrArg (fun f => E.inv ≫ f ≫ E.inv) hE
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h'
    exact h'.symm
  refine ⟨DerivedCategory.Plus.ι.mapIso E.symm, fun r ↦ ?_⟩
  simp only [WeilConjectures.CurveTrace.Trace.compactFrobenius, Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp]
  exact congrArg (fun f => DerivedCategory.Plus.ι.map f) (WeilConjectures.CurveTrace.Trace.end_pow_comm _ _ _ hE' r)

end Push

end WeilConjectures.TraceFormula.Glue

end

end
