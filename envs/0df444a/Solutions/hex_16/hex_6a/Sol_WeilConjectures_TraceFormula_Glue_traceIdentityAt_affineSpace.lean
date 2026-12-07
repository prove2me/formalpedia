-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.traceIdentityAt_affineSpace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T19:17:09.914887+00:00
-- url     : https://prove2.me/submissions/cc3e9b53-0a11-4544-b63f-59a271edbe9e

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
import Mathlib.AlgebraicGeometry.AffineSpace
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
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9f.hex_93.Def_FiniteFields_FiniteField_Extension
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_4d.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeCompact
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_e8.hex_e4.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorStalks
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull
import Definitions.hex_39.hex_51.Def_WeilConjectures_TraceFormula_AdditivityProjStalk
import Definitions.hex_e6.hex_57.Def_WeilConjectures_TraceFormula_GlueAffine
import Definitions.hex_0b.hex_c5.Def_WeilConjectures_TraceFormula_GlueAffineAux
import Definitions.hex_b8.hex_ee.Def_WeilConjectures_TraceFormula_GlueDefs
import Definitions.hex_ec.hex_d6.Def_WeilConjectures_TraceFormula_GlueFibration
import Definitions.hex_6a.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfBC
import Definitions.hex_12.hex_57.Def_WeilConjectures_TraceFormula_GlueProjective
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup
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
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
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
import Theorems.hex_dc.hex_37.Thm_WeilConjectures_CurveTrace_CompactFrobenius_nativeOriginalCompactFrobenius_naturality
import Theorems.hex_f9.hex_c0.Thm_WeilConjectures_CurveTrace_Trace_IsCtf_pullback
import Theorems.hex_05.hex_11.Thm_WeilConjectures_CurveTrace_Trace_exists_lcc_open_of_constructible
import Theorems.hex_5c.hex_e8.Thm_WeilConjectures_CurveTrace_Trace_exists_openClosed_shortExact
import Theorems.hex_22.hex_1f.Thm_WeilConjectures_CurveTrace_Trace_exists_shortExact_perfect_models
import Theorems.hex_4b.hex_22.Thm_WeilConjectures_CurveTrace_Trace_fixedPointTrace_additive
import Theorems.hex_16.hex_c1.Thm_WeilConjectures_CurveTrace_Trace_isCtf_singlePlus
import Theorems.hex_b8.hex_d0.Thm_WeilConjectures_CurveTrace_Trace_traceIdentityAt_curve_lcc
import Theorems.hex_b7.hex_4a.Thm_WeilConjectures_CurveTrace_Trace_traceIdentityAt_finite_sheaf
import Theorems.hex_99.hex_d4.Thm_WeilConjectures_CurveTrace_Trace_traceIdentityAt_of_sheaves
import Theorems.hex_52.hex_0d.Thm_WeilConjectures_CurveTrace_hsTrace_eq_add_of_splitting
import Theorems.hex_f0.hex_de.Thm_WeilConjectures_TraceFormula_Additivity_perfectTrace_unique
import Theorems.hex_a5.hex_0b.Thm_WeilConjectures_TraceFormula_Glue_compactComparable_RfShriek
import Theorems.hex_2f.hex_95.Thm_WeilConjectures_TraceFormula_Glue_derivedBaseChangeIso_of_isIso
import Theorems.hex_ee.hex_3f.Thm_WeilConjectures_TraceFormula_Glue_fixedPointTrace_fibres_aux
import Theorems.hex_8b.hex_8c.Thm_WeilConjectures_TraceFormula_Glue_isCtf_RfShriek_line
import Theorems.hex_a4.hex_da.Thm_WeilConjectures_TraceFormula_Glue_isIso_of_geomPt_fibers
import Theorems.hex_e2.hex_a0.Thm_WeilConjectures_TraceFormula_Glue_isIso_stalk_derivedBaseChangeLambda_single_finite
import Theorems.hex_ee.hex_58.Thm_WeilConjectures_TraceFormula_Glue_isProjectiveOver_of_locallyProjective
import Theorems.hex_a4.hex_fb.Thm_WeilConjectures_TraceFormula_Glue_lineFibration_spec
import Theorems.hex_93.hex_46.Thm_WeilConjectures_TraceFormula_Glue_locallyProjective_pullback_snd_point
import Theorems.hex_8c.hex_60.Thm_WeilConjectures_TraceFormula_Glue_rhoIso_of_single
import Theorems.hex_49.hex_11.Thm_WeilConjectures_TraceFormula_Glue_traceIdentityAt_of_compactification
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.CurveTrace.Trace.pointFibreAdditiveFormalism

section

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded {C : CochainComplex (ModuleCat R) ℤ} (hC : WeilConjectures.CurveTrace.IsBounded C)
    {M : Type*} [AddCommMonoid M] (f : ℤ → M) (hf : ∀ n, Subsingleton (C.X n) → f n = 0) :
    f.HasFiniteSupport := by
  obtain ⟨S, hS⟩ := hC
  refine S.finite_toSet.subset fun n hn ↦ ?_
  by_contra h
  exact hn (hf n (hS n h))

variable {C D : CochainComplex (ModuleCat R) ℤ}

lemma _root_.WeilConjectures.CurveTrace.hsTrace_of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    [Module.Finite R M] [Module.Projective R M] (f : M →ₗ[R] M) : WeilConjectures.CurveTrace.hsTrace f = 0 := by
  rw [show f = 0 from LinearMap.ext fun _ ↦ Subsingleton.elim _ _, WeilConjectures.CurveTrace.hsTrace_zero]

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

lemma _root_.WeilConjectures.CurveTrace.hasFiniteSupport_degTrace (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    (fun n ↦ (n.negOnePow : ℤ) • WeilConjectures.CurveTrace.degTrace φ n).HasFiniteSupport :=
  WeilConjectures.CurveTrace.hasFiniteSupport_of_isBounded hC _ fun n h ↦ by
    rw [WeilConjectures.CurveTrace.degTrace, WeilConjectures.CurveTrace.hsTrace_of_subsingleton (M := C.X n), smul_zero]

variable [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]

section Additivity

variable (S : ShortComplex (HomologicalComplex (ModuleCat R) (ComplexShape.up ℤ)))
  [∀ n, Module.Finite R (S.X₁.X n)] [∀ n, Module.Projective R (S.X₁.X n)]
  [∀ n, Module.Finite R (S.X₂.X n)] [∀ n, Module.Projective R (S.X₂.X n)]
  [∀ n, Module.Finite R (S.X₃.X n)] [∀ n, Module.Projective R (S.X₃.X n)]


lemma _root_.WeilConjectures.CurveTrace.degTrace_of_splitting (Φ : S ⟶ S) (n : ℤ)
    (σ : (S.map (eval _ _ n)).Splitting) :
    WeilConjectures.CurveTrace.degTrace Φ.τ₂ n = WeilConjectures.CurveTrace.degTrace Φ.τ₁ n + WeilConjectures.CurveTrace.degTrace Φ.τ₃ n := by
  have hri := congrArg ModuleCat.Hom.hom σ.f_r
  have hps := congrArg ModuleCat.Hom.hom σ.s_g
  have hid := congrArg ModuleCat.Hom.hom σ.id
  have hi := congrArg (fun f : S.X₁ ⟶ S.X₂ ↦ (f.f n).hom) Φ.comm₁₂
  have hp := congrArg (fun f : S.X₂ ⟶ S.X₃ ↦ (f.f n).hom) Φ.comm₂₃
  simp only [comp_f, ModuleCat.hom_comp] at hi hp
  rw [ModuleCat.hom_comp, ModuleCat.hom_id] at hri hps
  rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_id] at hid
  exact WeilConjectures.CurveTrace.hsTrace_eq_add_of_splitting (S.f.f n).hom (S.g.f n).hom σ.r.hom σ.s.hom hri hps hid
    hi.symm hp


theorem _root_.WeilConjectures.CurveTrace.altTrace_of_splitting (Φ : S ⟶ S)
    (σ : ∀ n, Nonempty (S.map (eval _ _ n)).Splitting)
    (h₁ : WeilConjectures.CurveTrace.IsBounded S.X₁) (h₃ : WeilConjectures.CurveTrace.IsBounded S.X₃) :
    WeilConjectures.CurveTrace.altTrace Φ.τ₂ = WeilConjectures.CurveTrace.altTrace Φ.τ₁ + WeilConjectures.CurveTrace.altTrace Φ.τ₃ := by
  rw [WeilConjectures.CurveTrace.altTrace, WeilConjectures.CurveTrace.altTrace, WeilConjectures.CurveTrace.altTrace,
    ← finsum_add_distrib (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace h₁ _) (WeilConjectures.CurveTrace.hasFiniteSupport_degTrace h₃ _)]
  exact finsum_congr fun n ↦ by rw [WeilConjectures.CurveTrace.degTrace_of_splitting S Φ n (σ n).some, smul_add]


theorem _root_.WeilConjectures.CurveTrace.altTrace_of_shortExact (hS : S.ShortExact) (Φ : S ⟶ S)
    (h₁ : WeilConjectures.CurveTrace.IsBounded S.X₁) (h₃ : WeilConjectures.CurveTrace.IsBounded S.X₃) :
    WeilConjectures.CurveTrace.altTrace Φ.τ₂ = WeilConjectures.CurveTrace.altTrace Φ.τ₁ + WeilConjectures.CurveTrace.altTrace Φ.τ₃ := by
  apply WeilConjectures.CurveTrace.altTrace_of_splitting S Φ _ h₁ h₃
  intro n
  have : Projective (S.map (eval (ModuleCat R) (ComplexShape.up ℤ) n)).X₃ := by
    change Projective (S.X₃.X n)
    infer_instance
  exact ⟨((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS n).splittingOfProjective⟩

end Additivity

end WeilConjectures.CurveTrace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

universe u v

section Algebra

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]

theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    (h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ (WeilConjectures.CurveTrace.Trace.derivedTrace A φ) := by
  classical
  rw [WeilConjectures.CurveTrace.Trace.derivedTrace, dif_pos h]
  exact h.choose_spec


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.of_iso {A B : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) {t : WeilConjectures.CurveTrace.TraceQuot (R := R)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := by
  obtain ⟨P, h₁, h₂, hP, e', c, hc, rfl⟩ := h
  refine ⟨P, h₁, h₂, hP, e' ≪≫ e, c, ?_, rfl⟩
  simp only [Iso.trans_hom, ← Category.assoc, hc]
  simp only [Category.assoc, he]

end Algebra

section Unique

variable {R : Type u} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    {t t' : WeilConjectures.CurveTrace.TraceQuot (R := R)} (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) (h' : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t') :
    t = t' := by
  obtain ⟨P, _, _, hP, e, c, hc, rfl⟩ := h
  obtain ⟨P', _, _, hP', e', c', hc', rfl⟩ := h'
  refine WeilConjectures.TraceFormula.Additivity.perfectTrace_unique hP hP' (e ≪≫ e'.symm) c c' ?_
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hc]
  simp only [Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, hc', Iso.inv_hom_id_assoc]

theorem _root_.WeilConjectures.CurveTrace.Trace.HasDerivedTrace.derivedTrace_eq {A : DerivedCategory (ModuleCat.{v} R)} {φ : A ⟶ A}
    {t : WeilConjectures.CurveTrace.TraceQuot (R := R)} (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t) : WeilConjectures.CurveTrace.Trace.derivedTrace A φ = t :=
  (WeilConjectures.CurveTrace.Trace.hasDerivedTrace_derivedTrace ⟨t, h⟩).unique h

end Unique

section Sheaves

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

end Sheaves

section Terms

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Terms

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


theorem _root_.WeilConjectures.CurveTrace.Trace.end_pow_comm {C : Type*} [Category C] {A B : C} (e : A ⟶ B) (f : End A) (g : End B)
    (h : f ≫ e = e ≫ g) (r : ℕ) : (f ^ r : End A) ≫ e = e ≫ (g ^ r : End B) := by
  induction r with
  | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
  | succ r ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, Category.assoc, h, ← Category.assoc, ih,
      Category.assoc]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section OnComplexGeneric

end OnComplexGeneric

section TotalPull

end TotalPull

section FrobTotal

open CategoryTheory.Abelian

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

section Iso

variable {R : Type} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso {A B : DerivedCategory (ModuleCat.{1} R)} {φ : A ⟶ A} {ψ : B ⟶ B}
    (e : A ≅ B) (he : φ ≫ e.hom = e.hom ≫ ψ) : WeilConjectures.CurveTrace.Trace.derivedTrace A φ = WeilConjectures.CurveTrace.Trace.derivedTrace B ψ := by
  classical
  have he' : ψ ≫ e.symm.hom = e.symm.hom ≫ φ := by
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  by_cases h : ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace A φ t
  · obtain ⟨t, ht⟩ := h
    rw [ht.derivedTrace_eq, (ht.of_iso e he).derivedTrace_eq]
  · have h' : ¬ ∃ t, WeilConjectures.CurveTrace.Trace.HasDerivedTrace B ψ t := fun ⟨t, ht⟩ ↦ h ⟨t, ht.of_iso e.symm he'⟩
    rw [WeilConjectures.CurveTrace.Trace.derivedTrace, WeilConjectures.CurveTrace.Trace.derivedTrace, dif_neg h, dif_neg h']

end Iso

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section IsoK

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ) :
    WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j K r ≫ (DerivedCategory.Plus.ι.mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom =
    (DerivedCategory.Plus.ι.mapIso
      ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedCompactSections (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).mapIso
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).mapIso e))).hom ≫
      WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j L r := by
  simp only [Functor.mapIso_hom, WeilConjectures.CurveTrace.Trace.compactFrobenius, ← Functor.map_comp]
  congr 1
  exact WeilConjectures.CurveTrace.Trace.end_pow_comm _ _ _ (WeilConjectures.CurveTrace.CompactFrobenius.nativeOriginalCompactFrobenius_naturality n p c j e.hom).symm r

theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ) :
    WeilConjectures.CurveTrace.Trace.compactTrace n p c j K r = WeilConjectures.CurveTrace.Trace.compactTrace n p c j L r :=
  WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)

theorem _root_.WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L) (r : ℕ)
    [NeZero r] (h : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j K r) : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j L r := by
  have hT : WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j K r = WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c j L r := by
    refine finsum_congr fun x ↦ ?_
    exact WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ ((WeilConjectures.CurveTrace.Trace.pullbackPlus n x.1).mapIso e) 1
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt at h ⊢
  rw [← hT]
  exact h.of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)

end IsoK

section ExactDerived

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} [CategoryTheory.Category.{v₁} C]
  [CategoryTheory.Category.{v₂} D] [CategoryTheory.Category.{v₃} E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : C ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end ExactDerived

section Triangle

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

omit [NeZero n] in

theorem _root_.WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso {K L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)} (e : K ≅ L)
    (r : ℕ) {t : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j K) (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j K r) t) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j L) (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j L r) t :=
  h.of_iso _ (WeilConjectures.CurveTrace.Trace.compactFrobenius_iso_comm n p c j e r)


theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_of_shortExact (S : ShortComplex (CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) ℤ))
    (hS : S.ShortExact) (m : ℤ) [i₁ : S.X₁.IsStrictlyGE m] [i₂ : S.X₂.IsStrictlyGE m]
    [i₃ : S.X₃.IsStrictlyGE m] (r : ℕ) {t₁ t₃ : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h₁ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₁ m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₁ m) r) t₁)
    (h₃ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₃ m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₃ m) r) t₃) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₂ m))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c j (WeilConjectures.CurveTrace.Trace.plusOf n S.X₂ m) r) (t₁ + t₃) := by
  obtain ⟨T, hT, Φ, f₁, p₁, f₂, p₂, f₃, p₃, b₁, b₂, b₃, e₁, e₂, e₃, he₁, he₂, he₃⟩ :=
    WeilConjectures.CurveTrace.Trace.exists_shortExact_perfect_models n p c j S hS m r ⟨t₁, h₁⟩ ⟨t₃, h₃⟩
  have ht₁ : WeilConjectures.CurveTrace.altTrace Φ.τ₁ = t₁ :=
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique ⟨T.X₁, f₁, p₁, b₁, e₁, Φ.τ₁, he₁, rfl⟩ h₁
  have ht₃ : WeilConjectures.CurveTrace.altTrace Φ.τ₃ = t₃ :=
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace.unique ⟨T.X₃, f₃, p₃, b₃, e₃, Φ.τ₃, he₃, rfl⟩ h₃
  refine ⟨T.X₂, f₂, p₂, b₂, e₂, Φ.τ₂, he₂, ?_⟩
  rw [← ht₁, ← ht₃]
  exact WeilConjectures.CurveTrace.altTrace_of_shortExact T hT Φ b₁ b₃

end Triangle

section OpenClosed

variable {X U U' Z Zb : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j'] (iZ : Z ⟶ U) [IsClosedImmersion iZ]
  (cZ : Zb ⟶ Spec (.of κ)) (jZ : Z ⟶ Zb) [IsOpenImmersion jZ]

section Points

variable (r : ℕ) [NeZero r]

end Points


theorem _root_.WeilConjectures.CurveTrace.Trace.compactTrace_additive [IsProper c] [IsProper (iZ ≫ jX ≫ c)]
    (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) {t₁ t₂ : WeilConjectures.CurveTrace.TraceQuot (R := ZMod n)}
    (h₁ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c (j' ≫ jX) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n j').obj K))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c (j' ≫ jX) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n j').obj K) r) t₁)
    (h₂ : WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n (iZ ≫ jX ≫ c) (𝟙 Z) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n iZ).obj K))
      (WeilConjectures.CurveTrace.Trace.compactFrobenius n p (iZ ≫ jX ≫ c) (𝟙 Z) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n iZ).obj K) r) t₂) :
    WeilConjectures.CurveTrace.Trace.HasDerivedTrace (WeilConjectures.CurveTrace.Trace.compactSections n c jX K) (WeilConjectures.CurveTrace.Trace.compactFrobenius n p c jX K r) (t₁ + t₂) := by
  obtain ⟨S, hS, m, i₁, i₂, i₃, e, hS₁, hS₃⟩ :=
    WeilConjectures.CurveTrace.Trace.exists_openClosed_shortExact n p c jX j' iZ hcompl K r h₁ h₂
  exact WeilConjectures.CurveTrace.Trace.hasDerivedTrace_compact_of_iso n p c jX e r
    (WeilConjectures.CurveTrace.Trace.compactTrace_of_shortExact n p c jX S hS m r hS₁ hS₃)


theorem _root_.WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_open_closed [IsProper c] [IsProper (iZ ≫ jX ≫ c)]
    (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r]
    (h₁ : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c (j' ≫ jX) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n j').obj K) r)
    (h₂ : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p (iZ ≫ jX ≫ c) (𝟙 Z) ((WeilConjectures.CurveTrace.Trace.pullbackPlus n iZ).obj K) r) :
    WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c jX K r := by
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt at h₁ h₂ ⊢
  rw [WeilConjectures.CurveTrace.Trace.fixedPointTrace_additive n p c jX j' iZ (iZ ≫ jX ≫ c) (𝟙 Z) hcompl (Category.id_comp _) K r]
  exact WeilConjectures.CurveTrace.Trace.compactTrace_additive n p c jX j' iZ hcompl K r h₁ h₂

end OpenClosed

section Terms

end Terms

section Sheaves

end Sheaves

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudeSheafAssembly

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeSheafAssembly


theorem _root_.WeilConjectures.CurveTrace.Trace.traceIdentity_finite (hn : n.Coprime p) {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ))
    [IsFinite c] (j : W ⟶ Z) [IsOpenImmersion j] (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n))
    (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) : WeilConjectures.CurveTrace.Trace.TraceIdentity n p c j K := by
  intro r _
  haveI : IsProper c := inferInstance
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (f := c)
  haveI : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion (f := j)
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace c
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace j
  haveI : IsNoetherian W := ⟨⟩
  exact WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_sheaves n p c j r
    (fun F hc hf ↦ WeilConjectures.CurveTrace.Trace.traceIdentityAt_finite_sheaf n p hn c j F hc hf r) K hK

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section Transport


theorem _root_.WeilConjectures.CurveTrace.Trace.flatStalks_pullback {Y Y' : Scheme.{0}} (f : Y' ⟶ Y) (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)
    (hf : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj F) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed Y n F)) :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).obj F)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed Y' n _) := by
  rw [← WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.nativeFlatStalks_iff_flatStalks] at hf ⊢
  intro Ω _ _ s
  have := hf Ω (s ≫ f)
  exact Module.Flat.of_linearEquiv
    ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientStalkPullbackIso n f s).app F).toLinearEquiv.symm

end Transport

section Curve

end Curve

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]


theorem _root_.WeilConjectures.CurveTrace.Trace.isConstructibleTorsion_pullback' {Y Y' : Scheme.{0}} (f : Y' ⟶ Y) (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)
    (hF : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj F)) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f).obj F)) :=
  (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n f).app F)).mpr
    (FiniteFields.Etale.isConstructibleTorsion_pullback f hF)


theorem _root_.WeilConjectures.CurveTrace.Trace.traceIdentityAt_curve [IsNoetherian U] [GeometricallyIntegral c] (hn : n.Coprime p)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (hK : WeilConjectures.CurveTrace.Trace.IsCtf n K) (r : ℕ) [NeZero r] :
    WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j K r := by
  refine WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_sheaves n p c j r (fun F hc hf ↦ ?_) K hK
  obtain ⟨Z, iZ, _, _, U', j', _, hcompl, hlcc⟩ := WeilConjectures.CurveTrace.Trace.exists_lcc_open_of_constructible n c j F hc
  refine WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_open_closed n p c j j' iZ hcompl (WeilConjectures.CurveTrace.Trace.singlePlus n F) r ?_ ?_
  · -- 5.2 sur `U'`
    refine WeilConjectures.CurveTrace.Trace.traceIdentityAt_of_iso n p c (j' ≫ j) (WeilConjectures.CurveTrace.Trace.pullbackPlusSingleIso n j' F).symm r ?_
    exact WeilConjectures.CurveTrace.Trace.traceIdentityAt_curve_lcc n p c (j' ≫ j) hn _ hlcc (WeilConjectures.CurveTrace.Trace.flatStalks_pullback n j' F hf)
      (WeilConjectures.CurveTrace.Trace.isConstructibleTorsion_pullback' n j' F hc) r
  · -- 5.1 sur `Z`
    exact WeilConjectures.CurveTrace.Trace.traceIdentity_finite n p hn (iZ ≫ j ≫ c) (𝟙 Z) _ ((WeilConjectures.CurveTrace.Trace.isCtf_singlePlus n F hc hf).pullback n iZ) r

end WeilConjectures.CurveTrace.Trace

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


section 

universe u v

variable {R : Type u} [Ring R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end 

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.comm_symm {C : Type*} [Category C] {A B : C} {φ : A ⟶ A} {ψ : B ⟶ B} (e : A ≅ B)
    (he : φ ≫ e.hom = e.hom ≫ ψ) : ψ ≫ e.symm.hom = e.symm.hom ≫ φ := by
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_stalks (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n))
    (h : ∀ (q : ℤ) (t : Y'), IsIso ((Scheme.pointSmallEtale (WeilConjectures.Etale.geomPt Y' t)).sheafFiber (A := Ab.{1}).map
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).map ((DerivedCategory.Plus.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y' n) q).map
        ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M))))) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M) := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro q
  have := WeilConjectures.TraceFormula.Glue.isIso_of_geomPt_fibers _ (h q)
  exact isIso_of_fully_faithful (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n) _

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_single
    (h : ∀ G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n, IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app (WeilConjectures.CurveTrace.Trace.singlePlus n G)))
    (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M) :=
  WeilConjectures.TraceFormula.Glue.rhoIso_of_single (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π') (WeilConjectures.TraceFormula.Glue.baseChangeΛ n g π g' π' H) h M

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_finite [NeZero n] {k : Type} [Field k] [PerfectField k]
    [IsProper g] (hg : WeilConjectures.TraceFormula.Additivity.LocallyProjective k g) {κ' : Type} [Field κ'] [Finite κ']
    (eY : Y' ≅ Spec (.of κ')) (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n g π g' π' H).app M) :=
  WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_single n g π g' π' H (fun G ↦
    WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_of_stalks n g π g' π' H _ fun q t ↦
      WeilConjectures.TraceFormula.Glue.isIso_stalk_derivedBaseChangeLambda_single_finite n g π g' π' H hg eY G q t) M

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_projectiveSpace_toSpec_zero (K : Type) [Field K] :
    IsIso (projectiveSpace.toSpec K 0) := by
  have h : projectiveSpace.toSpec K 0 = ProjSpace.π K 0 := WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π K 0
  rw [h]; infer_instance


theorem _root_.WeilConjectures.TraceFormula.Glue.isProjectiveOver_id (K : Type) [Field K] :
    WeilConjectures.IsProjectiveOver K (𝟙 (Spec (.of K))) := by
  have := WeilConjectures.TraceFormula.Glue.isIso_projectiveSpace_toSpec_zero K
  exact ⟨0, inv (projectiveSpace.toSpec K 0), inferInstance, IsIso.inv_hom_id _⟩

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

set_option Elab.async false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra


theorem _root_.WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase {κ : Type} [Field κ] {P V : Scheme.{0}} (fbar : P ⟶ V)
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ']
    (y : Spec (.of κ') ⟶ V) : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ' (pullback.snd fbar y) := by
  exact WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_snd_point fbar hproj y

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.TraceFormula.Glue.derivedBaseChangeIso_finite [NeZero n] {X Y X' : Scheme.{0}} {κ' : Type} [Field κ']
    [Finite κ'] (g : X ⟶ Y) (π : Spec (.of κ') ⟶ Y) (g' : X' ⟶ Spec (.of κ')) (π' : X' ⟶ X)
    (H : IsPullback π' g' g π) {k : Type} [Field k] [PerfectField k]
    [IsProper g] (hg : WeilConjectures.TraceFormula.Additivity.LocallyProjective k g) (M : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    Nonempty ((WeilConjectures.CurveTrace.Trace.pullbackPlus n π).obj
        ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).rightDerivedFunctorPlus.obj M) ≅
      (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g').rightDerivedFunctorPlus.obj
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n π').obj M)) :=
  WeilConjectures.TraceFormula.Glue.derivedBaseChangeIso_of_isIso n g π g' π' H M
    (WeilConjectures.TraceFormula.Glue.isIso_derivedBaseChangeΛ_finite n g π g' π' H hg (Iso.refl _) M)


theorem _root_.WeilConjectures.TraceFormula.Glue.RfShriekΛ_pullback_finitePoint_iso [NeZero n] {κ : Type} [Field κ] [PerfectField κ]
    {U P V : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (fbar : P ⟶ V) [IsProper fbar]
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ'] [Finite κ']
    (y : Spec (.of κ') ⟶ V) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) :
    Nonempty ((WeilConjectures.CurveTrace.Trace.pullbackPlus n y).obj ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) ≅
      (WeilConjectures.TraceFormula.Glue.RfShriekΛ n (pullback.snd j (pullback.fst fbar y)) (pullback.snd fbar y)).obj
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y))).obj K)) := by
  obtain ⟨a⟩ := WeilConjectures.TraceFormula.Glue.derivedBaseChangeIso_finite n fbar y (pullback.snd fbar y) (pullback.fst fbar y)
    (IsPullback.of_hasPullback fbar y) hproj ((WeilConjectures.CurveTrace.CoefficientComplex.nativeDerivedShriekPlus j n).obj K)
  let b := (WeilConjectures.CurveTrace.CompactFrobenius.nativeShriekPullbackPlusIso n j (pullback.fst fbar y)
    (pullback.fst j (pullback.fst fbar y)) (pullback.snd j (pullback.fst fbar y))
    (IsPullback.of_hasPullback _ _)).app K
  exact ⟨a ≪≫ (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n (pullback.snd fbar y)).rightDerivedFunctorPlus.mapIso b⟩

variable [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]


theorem _root_.WeilConjectures.TraceFormula.Glue.localTrace_eq_of_compact_fibre {Y V U P : Scheme.{0}} (cY : Y ⟶ Spec (.of κ))
    (jV : V ⟶ Y) [IsOpenImmersion jV] (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ V)
    [IsProper fbar] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r]
    (y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r)
    (H1 : ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) ≅
        WeilConjectures.CurveTrace.Trace.compactSections n (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (pullback.snd j (pullback.fst fbar y.1)) (pullback.snd fbar y.1)).obj
            ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K)),
      ∀ r', WeilConjectures.CurveTrace.Trace.compactFrobenius n p (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) r' ≫ e.hom =
        e.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
          ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n (pullback.snd j (pullback.fst fbar y.1)) (pullback.snd fbar y.1)).obj
            ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K)) r') :
    WeilConjectures.CurveTrace.Trace.localTrace n p cY jV r ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) y =
      WeilConjectures.CurveTrace.Trace.compactTrace n p (pullback.snd fbar y.1) (pullback.snd j (pullback.fst fbar y.1))
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (pullback.fst j (pullback.fst fbar y.1))).obj K) 1 := by
  obtain ⟨e, he⟩ := H1
  obtain ⟨b⟩ := WeilConjectures.TraceFormula.Glue.RfShriekΛ_pullback_finitePoint_iso n j fbar hproj y.1 K
  unfold WeilConjectures.CurveTrace.Trace.localTrace
  rw [WeilConjectures.CurveTrace.Trace.compactTrace_eq_of_iso n p _ _ b 1]
  exact (WeilConjectures.CurveTrace.Trace.derivedTrace_eq_of_iso e (he 1)).symm

section Comparable

end Comparable

section Assembly

end Assembly

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable {X U P V Y : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (cY : Y ⟶ Spec (.of κ)) (jV : V ⟶ Y) [IsOpenImmersion jV]
  (j : U ⟶ P) [IsOpenImmersion j] (fbar : P ⟶ V)

section Fibre

variable {κ' : Type} [Field κ'] (y : Spec (.of κ') ⟶ V)

end Fibre


theorem _root_.WeilConjectures.TraceFormula.Glue.compactSections_RfShriek [IsProper c] [IsProper cY] [IsProper fbar]
    (hc : WeilConjectures.IsProjectiveOver κ c) (hcY : WeilConjectures.IsProjectiveOver κ cY)
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) :
    ∃ e : WeilConjectures.CurveTrace.Trace.compactSections n c jX K ≅ WeilConjectures.CurveTrace.Trace.compactSections n cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K),
      ∀ r, WeilConjectures.CurveTrace.Trace.compactFrobenius n p c jX K r ≫ e.hom =
        e.hom ≫ WeilConjectures.CurveTrace.Trace.compactFrobenius n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) r :=
  -- étapes 1–6 de `GlueFibrationRf` (SGA 4 XVII 3.2.6, 5.1.6, 5.1.8 (a) ; *Rapport* 1.3, 1.4)
  WeilConjectures.TraceFormula.Glue.compactComparable_RfShriek n p c jX cY jV j fbar hc hcY hproj hcomp K


theorem _root_.WeilConjectures.TraceFormula.Glue.localTrace_RfShriek [IsProper fbar] (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r] (y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r) :
    WeilConjectures.CurveTrace.Trace.localTrace n p cY jV r ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) y =
      WeilConjectures.CurveTrace.Trace.compactTrace n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1)
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.TraceFormula.Glue.fibreProj j fbar y.1)).obj K) 1 := by
  -- changement de base en `y` (SGA 4 XVII 5.2.6, résidu `RfShriekΛ_pullback_point_iso`), puis 6.C
  -- pour `T″` sur la fibre `U_y ⊂ P_y → Spec 𝔽_{q^r}` (`compactSections_RfShriek`, `r = 1`)
  exact WeilConjectures.TraceFormula.Glue.localTrace_eq_of_compact_fibre n p cY jV j fbar hproj K r y
    (WeilConjectures.TraceFormula.Glue.compactSections_RfShriek n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1) (𝟙 _) (𝟙 _)
      (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1)
      (WeilConjectures.TraceFormula.Glue.isProjectiveOver_of_locallyProjective _ _ (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase fbar hproj y.1))
      (WeilConjectures.TraceFormula.Glue.isProjectiveOver_id _) (WeilConjectures.TraceFormula.Glue.locallyProjective_fibreBase fbar hproj y.1)
      (by simp only [Category.comp_id]) _)


theorem _root_.WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres [IsProper c] [IsProper cY] [IsProper fbar]
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c)
    (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ) [NeZero r] :
    WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c jX K r =
      ∑ᶠ y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r,
        WeilConjectures.CurveTrace.Trace.fixedPointTrace n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1)
          ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.TraceFormula.Glue.fibreProj j fbar y.1)).obj K) 1 := by
  -- partition des points selon leur image, termes locaux par `pullbackPlusCompIso` et
  -- changement de corps (`GlueFibrationAux`, *Rapport* 6.C, FK II 3.14 (3))
  exact WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres_aux n p c jX cY jV j fbar hcomp K r


theorem _root_.WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_fibres [IsProper c] [IsProper cY] [IsProper fbar]
    (hc : WeilConjectures.IsProjectiveOver κ c) (hcY : WeilConjectures.IsProjectiveOver κ cY)
    (hproj : WeilConjectures.TraceFormula.Additivity.LocallyProjective κ fbar)
    (hcomp : j ≫ fbar ≫ jV ≫ cY = jX ≫ c) (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n)) (r : ℕ)
    [NeZero r]
    (hfib : ∀ y : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p cY jV r,
      WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p (WeilConjectures.TraceFormula.Glue.fibreBase fbar y.1) (WeilConjectures.TraceFormula.Glue.fibreOpen j fbar y.1)
        ((WeilConjectures.CurveTrace.Trace.pullbackPlus n (WeilConjectures.TraceFormula.Glue.fibreProj j fbar y.1)).obj K) 1)
    (hbase : WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) r) :
    WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c jX K r := by
  obtain ⟨e, he⟩ := WeilConjectures.TraceFormula.Glue.compactSections_RfShriek n p c jX cY jV j fbar hc hcY hproj hcomp K
  have hT : WeilConjectures.CurveTrace.Trace.fixedPointTrace n p c jX K r =
      WeilConjectures.CurveTrace.Trace.fixedPointTrace n p cY jV ((WeilConjectures.TraceFormula.Glue.RfShriekΛ n j fbar).obj K) r := by
    rw [WeilConjectures.TraceFormula.Glue.fixedPointTrace_fibres n p c jX cY jV j fbar hcomp K r, WeilConjectures.CurveTrace.Trace.fixedPointTrace]
    refine finsum_congr fun y ↦ ?_
    rw [WeilConjectures.TraceFormula.Glue.localTrace_RfShriek n p c jX cY jV j fbar hproj hcomp K r y]
    exact ((hfib y).derivedTrace_eq).symm
  unfold WeilConjectures.CurveTrace.Trace.TraceIdentityAt at hbase ⊢
  rw [hT]
  exact hbase.of_iso e.symm (WeilConjectures.TraceFormula.Glue.comm_symm e (he r))

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


variable (n : ℕ) [NeZero n] (κ : Type) [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.isFinite_affToSpec_zero : IsFinite (WeilConjectures.TraceFormula.Glue.affToSpec κ 0) := by
  infer_instance


theorem _root_.WeilConjectures.TraceFormula.Glue.exists_compactification_affineSpace (d : ℕ) :
    ∃ (Y : Scheme.{0}) (cY : Y ⟶ Spec (.of κ)) (_ : IsProper cY) (jV : WeilConjectures.TraceFormula.Glue.Aff κ d ⟶ Y)
      (_ : IsOpenImmersion jV),
      jV ≫ cY = WeilConjectures.TraceFormula.Glue.affToSpec κ d ∧ WeilConjectures.IsProjectiveOver κ cY := by
  -- `ℙ^d ⊃ D₊(X_d) ≅ 𝔸^d` (`GlueAffineAux`, Hartshorne I.2)
  exact WeilConjectures.TraceFormula.Glue.exists_compactification_affineSpace_aux κ d

variable {κ}

theorem _root_.solution (hn : n.Coprime p) (d : ℕ) :
    ∀ {X : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsProper c] (j : WeilConjectures.TraceFormula.Glue.Aff κ d ⟶ X)
      [IsOpenImmersion j] (_ : j ≫ c = WeilConjectures.TraceFormula.Glue.affToSpec κ d) (_ : WeilConjectures.IsProjectiveOver κ c)
      (K : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.TraceFormula.Glue.Aff κ d) n))
      (_ : WeilConjectures.CurveTrace.Trace.IsCtf n K) (r : ℕ) [NeZero r], WeilConjectures.CurveTrace.Trace.TraceIdentityAt n p c j K r := by
  induction d with
  | zero =>
    intro X c _ j _ hj hc K hK r _
    have := WeilConjectures.TraceFormula.Glue.isFinite_affToSpec_zero κ
    refine WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_compactification n p (WeilConjectures.TraceFormula.Glue.affToSpec κ 0) (𝟙 _) c j ?_
      (WeilConjectures.TraceFormula.Glue.isProjectiveOver_affToSpec_zero κ) hc K r ?_
    · rw [Category.id_comp, hj]
    · exact WeilConjectures.CurveTrace.Trace.traceIdentity_finite n p hn (WeilConjectures.TraceFormula.Glue.affToSpec κ 0) (𝟙 _) K hK r
  | succ d ih =>
    intro X c _ j _ hj hc K hK r _
    obtain ⟨hfproj, hcomp, hfib⟩ := WeilConjectures.TraceFormula.Glue.lineFibration_spec κ d
    have hcomp' : WeilConjectures.TraceFormula.Glue.lineChart κ d ≫ WeilConjectures.TraceFormula.Glue.lineBar κ d ≫ WeilConjectures.TraceFormula.Glue.affToSpec κ d = WeilConjectures.TraceFormula.Glue.affToSpec κ (d + 1) := hcomp
    obtain ⟨Y, cY, _, jV, _, hjV, hYproj⟩ := WeilConjectures.TraceFormula.Glue.exists_compactification_affineSpace κ d
    refine WeilConjectures.TraceFormula.Glue.traceIdentityAt_of_fibres n p c j cY jV (WeilConjectures.TraceFormula.Glue.lineChart κ d) (WeilConjectures.TraceFormula.Glue.lineBar κ d) hc hYproj
      hfproj ?_ K r
      (fun y ↦ ?_) ?_
    · rw [hjV, hcomp', hj]
    · -- les fibres `𝔸¹ ⊂ ℙ¹` sur `𝔽_{q^r}` : le cas de base T.2
      obtain ⟨h₁, h₂, h₃⟩ := hfib (FiniteField.Extension κ p r) y.1
      exact WeilConjectures.CurveTrace.Trace.traceIdentityAt_curve n p (WeilConjectures.TraceFormula.Glue.fibreBase (WeilConjectures.TraceFormula.Glue.lineBar κ d) y.1)
        (WeilConjectures.TraceFormula.Glue.fibreOpen (WeilConjectures.TraceFormula.Glue.lineChart κ d) (WeilConjectures.TraceFormula.Glue.lineBar κ d) y.1) hn _
        (hK.pullback n _) 1
    · -- la base `𝔸^d`, avec `Rf_!K ∈ D^b_ctf` (4.9)
      exact ih cY jV hjV hYproj _ (WeilConjectures.TraceFormula.Glue.isCtf_RfShriek_line κ n p hn d hK) r

end WeilConjectures.TraceFormula.Glue

end

end
