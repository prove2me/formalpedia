-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Glue.canonicalBC_derived_single_isIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:11:38.415485+00:00
-- url     : https://prove2.me/submissions/37a5aa8e-e257-41b9-9b1b-985b144789d2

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
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.CategoryTheory.Preadditive.Basic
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_fd.hex_9a.Def_WeilConjectures_Etale_CohPullbackIso
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_7a.hex_17.Def_WeilConjectures_Etale_HenselianSpecSections
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange
import Definitions.hex_1e.hex_84.Def_WeilConjectures_Etale_LambdaInjKill
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_8f.hex_49.Def_WeilConjectures_HigherDirectImage_CurveFibre
import Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull
import Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes
import Definitions.hex_41.hex_29.Def_WeilConjectures_TraceFormula_GlueCtfLineCanonicalBCClosed
import Definitions.hex_6a.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfBC
import Definitions.hex_2f.hex_5a.Def_WeilConjectures_TraceFormula_GlueFibrationRfResidueSquareFibre
import Definitions.hex_12.hex_57.Def_WeilConjectures_TraceFormula_GlueProjective
import Definitions.hex_96.hex_23.Def_WeilConjectures_TraceFormula_ProjGoodFinite
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points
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
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
import Theorems.hex_9b.hex_84.Thm_WeilConjectures_TraceFormula_Glue_canonicalBC_identity_closedPoint_isIso
import Theorems.hex_b3.hex_d9.Thm_WeilConjectures_TraceFormula_Glue_canonicalBC_identity_stalk_reflects_iso
import Theorems.hex_ad.hex_0b.Thm_WeilConjectures_TraceFormula_Glue_canonicalBC_kmap_isAlgebraic
import Theorems.hex_12.hex_2f.Thm_WeilConjectures_TraceFormula_Glue_derivedBaseChangeLambda_single_arrowIso
import Theorems.hex_19.hex_d4.Thm_WeilConjectures_TraceFormula_Glue_finitePoint_bijective_res_fieldExtension
import Theorems.hex_61.hex_35.Thm_WeilConjectures_TraceFormula_Glue_finitePoint_stalk_isIso_of_bijective_PhiBC
import Theorems.hex_b1.hex_11.Thm_WeilConjectures_TraceFormula_Glue_isGE_rightDerivedPlus
import Theorems.hex_dc.hex_29.Thm_WeilConjectures_TraceFormula_Proj_good_Ysh
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section ResComp

variable {X Y Z : Scheme.{0}} (a : Z ⟶ Y) (b : Y ⟶ X) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (q : ℕ)

lemma _root_.WeilConjectures.TraceFormula.Finiteness.res_comp_fun :
    ⇑(WeilConjectures.Etale.GabberAffine.res a ((FiniteFields.Etale.smallEtalePullback b).obj F) q) ∘ ⇑(WeilConjectures.Etale.GabberAffine.res b F q) =
      (fun z ↦ z.comp (Ext.mk₀ ((FiniteFields.Etale.smallEtalePullbackComp a b).app F).hom) (add_zero q)) ∘
        ⇑(WeilConjectures.Etale.GabberAffine.res (a ≫ b) F q) :=
  funext (WeilConjectures.HigherDirectImage.Res.res_comp a b F q)

lemma _root_.WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_left
    (ha : Function.Bijective (WeilConjectures.Etale.GabberAffine.res a ((FiniteFields.Etale.smallEtalePullback b).obj F) q)) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res b F q) ↔
      Function.Bijective (WeilConjectures.Etale.GabberAffine.res (a ≫ b) F q) := by
  rw [← Function.Bijective.of_comp_iff' ha, WeilConjectures.TraceFormula.Finiteness.res_comp_fun,
    Function.Bijective.of_comp_iff' (WeilConjectures.Etale.CohPb.ext_postcomp_bijective _ q)]

lemma _root_.WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_right (hb : Function.Bijective (WeilConjectures.Etale.GabberAffine.res b F q)) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res a ((FiniteFields.Etale.smallEtalePullback b).obj F) q) ↔
      Function.Bijective (WeilConjectures.Etale.GabberAffine.res (a ≫ b) F q) := by
  rw [← Function.Bijective.of_comp_iff _ hb, WeilConjectures.TraceFormula.Finiteness.res_comp_fun,
    Function.Bijective.of_comp_iff' (WeilConjectures.Etale.CohPb.ext_postcomp_bijective _ q)]

end ResComp

section Geom

end Geom

section Iso


end Iso

end WeilConjectures.TraceFormula.Finiteness

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency.types false

section WayOut

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives C']
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive] (γ : F ⟶ P ⋙ F')

omit [EnoughInjectives C] [EnoughInjectives C'] in

theorem _root_.WeilConjectures.TraceFormula.Glue.pullPlus_isGE (K : DerivedCategory.Plus C) (b : ℤ) [K.IsGE b] :
    ((WeilConjectures.TraceFormula.Additivity.pullPlus P).obj K).IsGE b := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  intro i hi
  exact (P.map_isZero (DerivedCategory.isZero_of_isGE (DerivedCategory.Plus.ι.obj K) b i hi)).of_iso
    ((DerivedCategory.homologyFunctor C' i).mapIso ((WeilConjectures.TraceFormula.Additivity.pullPlusιIso P).app K) ≪≫
      WeilConjectures.CurveTrace.Trace.mapDerivedCategoryHomologyIso P _ i)

end WayOut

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


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_map_of_arrowIso {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D)
    {A B A' B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} (e : Arrow.mk f ≅ Arrow.mk f')
    [IsIso (Φ.map f')] : IsIso (Φ.map f) := by
  have h := Arrow.iso_w e.symm
  simp only [Arrow.mk_hom] at h
  rw [h, Φ.map_comp, Φ.map_comp]
  infer_instance

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_single_stalk_arrowIso (A : Type) [CommRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.ProjLine.P1 A) n) (q : ℕ) :
    let κ := WeilConjectures.Etale.OSh s ⧸ IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s)
    let sκ : Spec (.of κ) ⟶ Spec (.of A) :=
      WeilConjectures.Etale.HenselPair.specMk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s)) ≫ WeilConjectures.Etale.ShStalk.tc s
    let H := IsPullback.of_hasPullback (WeilConjectures.ProjLine.P1.π A) sκ
    let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of κ)))).sheafFiber (A := Ab.{1})
    Nonempty (Arrow.mk (Φ.map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n).map
        ((DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).map
          ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n (WeilConjectures.ProjLine.P1.π A) sκ (pullback.snd (WeilConjectures.ProjLine.P1.π A) sκ)
            (pullback.fst (WeilConjectures.ProjLine.P1.π A) sκ) H).app (WeilConjectures.CurveTrace.Trace.singlePlus n G))))) ≅
      Arrow.mk (Φ.map (WeilConjectures.Etale.higherDirectImageBaseChange H q ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.ProjLine.P1 A) n).obj G)))) := by
  let κ := WeilConjectures.Etale.OSh s ⧸ IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s)
  let sκ : Spec (.of κ) ⟶ Spec (.of A) :=
    WeilConjectures.Etale.HenselPair.specMk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s)) ≫ WeilConjectures.Etale.ShStalk.tc s
  let H := IsPullback.of_hasPullback (WeilConjectures.ProjLine.P1.π A) sκ
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of κ)))).sheafFiber (A := Ab.{1})
  obtain ⟨e⟩ := WeilConjectures.TraceFormula.Glue.derivedBaseChangeLambda_single_arrowIso n (WeilConjectures.ProjLine.P1.π A) sκ
    (pullback.snd (WeilConjectures.ProjLine.P1.π A) sκ) (pullback.fst (WeilConjectures.ProjLine.P1.π A) sκ) H G q
  exact ⟨Φ.mapArrow.mapIso e⟩

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false


theorem _root_.WeilConjectures.TraceFormula.Glue.finitePoint_forget_isTorsion (n : ℕ) [NeZero n]
    {X : Scheme.{0}} (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) :
    WeilConjectures.Etale.HenselPair.IsTorsionSheaf ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj G) :=
  WeilConjectures.Etale.LambdaInj.isTorsionSheaf_of_nsmul_id (Nat.pos_of_ne_zero (NeZero.ne n))
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n G)


theorem _root_.WeilConjectures.TraceFormula.Glue.finitePoint_bijective_PhiBC_of_res
    {X Y X' Y' : Scheme.{0}} {g : X ⟶ Y} {π : Y' ⟶ Y}
    {g' : X' ⟶ Y'} {π' : X' ⟶ X} (H : IsPullback π' g' g π)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y')
    (q : ℕ) (G : FiniteFields.Etale.SmallEtaleAbelianSheaf X)
    (hRes : Function.Bijective (WeilConjectures.Etale.GabberAffine.res (WeilConjectures.Etale.ShStalk.phiY H s)
      ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.psh (s ≫ π) g)).obj G) q)) :
    Function.Bijective (WeilConjectures.Etale.ShStalk.PhiBC H s q G) := by
  have := WeilConjectures.Etale.ShStalk.isIso_thetaBC H s G
  have e : ⇑(WeilConjectures.Etale.ShStalk.PhiBC H s q G) =
      (fun z ↦ z.comp (Ext.mk₀ (asIso (WeilConjectures.Etale.ShStalk.thetaBC H s G)).hom) (add_zero q)) ∘
        ⇑(WeilConjectures.Etale.GabberAffine.res (WeilConjectures.Etale.ShStalk.phiY H s) ((FiniteFields.Etale.smallEtalePullback (WeilConjectures.Etale.ShStalk.psh (s ≫ π) g)).obj G) q) ∘
          (fun w ↦ w.comp (Ext.mk₀ ((WeilConjectures.Etale.CohPb.pstarIso (WeilConjectures.Etale.ShStalk.psh (s ≫ π) g)).app G).hom) (add_zero q)) :=
    funext (WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res H s q G)
  rw [e]
  exact (WeilConjectures.Etale.CohPb.ext_postcomp_bijective _ q).comp
    (hRes.comp (WeilConjectures.Etale.CohPb.ext_postcomp_bijective _ q))

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] {X : Scheme.{0}}
    (g : X ⟶ Spec (.of A)) [QuasiCompact g] [QuasiSeparated g]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_closedMap_comm :
    WeilConjectures.TraceFormula.Glue.canonicalBC_closedMap g s ≫ pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i s) =
      pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q' g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i' s) ≫ WeilConjectures.Etale.ShStalk.phiY (WeilConjectures.TraceFormula.Glue.canonicalBC_H g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_t s) :=
  (WeilConjectures.TraceFormula.Glue.finitePoint_phiY_closedFibre_square (WeilConjectures.TraceFormula.Glue.canonicalBC_H g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)).choose_spec.1


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_closedFibre_res_bijective
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf (pullback (WeilConjectures.TraceFormula.Glue.canonicalBC_q g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i s))) (j : ℕ) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res (WeilConjectures.TraceFormula.Glue.canonicalBC_closedMap g s) F j) := by
  let t := WeilConjectures.TraceFormula.Glue.canonicalBC_t s
  let sκ := WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s
  letI := (WeilConjectures.TraceFormula.Proj.kmapG sκ t).toAlgebra
  letI : Algebra.IsAlgebraic (WeilConjectures.TraceFormula.Proj.kG (t ≫ sκ)) (WeilConjectures.TraceFormula.Proj.kG t) := WeilConjectures.TraceFormula.Glue.canonicalBC_kmap_isAlgebraic s
  have hsquare := (WeilConjectures.TraceFormula.Glue.finitePoint_phiY_closedFibre_square (WeilConjectures.TraceFormula.Glue.canonicalBC_H g s) t).choose_spec.2
  exact WeilConjectures.TraceFormula.Glue.finitePoint_bijective_res_fieldExtension (WeilConjectures.TraceFormula.Proj.kG (t ≫ sκ)) (WeilConjectures.TraceFormula.Proj.kG t) hsquare F j

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_P1_source_good (K₀ : Type) [Field K₀] [PerfectField K₀]
    (A : Type) [CommRing A] [Algebra K₀ A] [Algebra.FiniteType K₀ A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    WeilConjectures.TraceFormula.Proj.Good (pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q (WeilConjectures.ProjLine.P1.π A) s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i s)) := by
  have hj : (WeilConjectures.TraceFormula.Glue.P1IsoPS A).hom ≫ ProjSpace.π A 1 = WeilConjectures.ProjLine.P1.π A := WeilConjectures.TraceFormula.Glue.P1IsoPS_hom_π A
  exact WeilConjectures.TraceFormula.Proj.good_Ysh K₀ (WeilConjectures.ProjLine.P1.π A) 1 (WeilConjectures.TraceFormula.Glue.P1IsoPS A).hom hj (WeilConjectures.TraceFormula.Glue.canonicalBC_t s ≫ WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_target_fibre_isIso {A : Type} [CommRing A] {X : Scheme.{0}}
    (g : X ⟶ Spec (.of A)) [QuasiCompact g] [QuasiSeparated g]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    IsIso (pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q' g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i' s)) := by
  have : IsIso (WeilConjectures.TraceFormula.Glue.canonicalBC_i' s) := WeilConjectures.TraceFormula.Glue.canonicalBC_identity_closedPoint_isIso (WeilConjectures.TraceFormula.Glue.canonicalBC_κ s)
  infer_instance


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_target_fibre_good {A : Type} [CommRing A] {X : Scheme.{0}}
    (g : X ⟶ Spec (.of A)) [QuasiCompact g] [QuasiSeparated g]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    WeilConjectures.TraceFormula.Proj.Good (pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q' g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i' s)) := by
  have : IsIso (pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q' g s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i' s)) :=
    WeilConjectures.TraceFormula.Glue.canonicalBC_target_fibre_isIso g s
  intro F _ q
  exact WeilConjectures.Etale.P1BaseChange.bijective_res_of_isIso _ F q

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false


theorem _root_.WeilConjectures.TraceFormula.Glue.res_bijective_of_closed_square
    {X X' Z Z' : Scheme.{0}} (φ : X' ⟶ X) (i : Z ⟶ X) (i' : Z' ⟶ X') (w : Z' ⟶ Z)
    (hcomm : w ≫ i = i' ≫ φ) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (q : ℕ)
    (hi : Function.Bijective (WeilConjectures.Etale.GabberAffine.res i F q))
    (hw : Function.Bijective (WeilConjectures.Etale.GabberAffine.res w ((FiniteFields.Etale.smallEtalePullback i).obj F) q))
    (hi' : Function.Bijective (WeilConjectures.Etale.GabberAffine.res i' ((FiniteFields.Etale.smallEtalePullback φ).obj F) q)) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res φ F q) := by
  have hc : Function.Bijective (WeilConjectures.Etale.GabberAffine.res (w ≫ i) F q) :=
    (WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_right w i F q hi).1 hw
  rw [hcomm] at hc
  exact (WeilConjectures.TraceFormula.Finiteness.bijective_res_iff_comp_left i' φ F q hi').2 hc


theorem _root_.WeilConjectures.TraceFormula.Glue.good_of_closed_square
    {X X' Z Z' : Scheme.{0}} [CompactSpace X'] [QuasiSeparatedSpace X']
    (φ : X' ⟶ X) (i : Z ⟶ X) (i' : Z' ⟶ X') (w : Z' ⟶ Z)
    (hcomm : w ≫ i = i' ≫ φ) (hi : WeilConjectures.TraceFormula.Proj.Good i) (hi' : WeilConjectures.TraceFormula.Proj.Good i')
    (hw : ∀ (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (q : ℕ), Function.Bijective (WeilConjectures.Etale.GabberAffine.res w F q)) :
    WeilConjectures.TraceFormula.Proj.Good φ := by
  intro F hF q
  have hFφ : WeilConjectures.Etale.HenselPair.IsTorsionSheaf ((FiniteFields.Etale.smallEtalePullback φ).obj F) :=
    WeilConjectures.Etale.P1BaseChange.isTorsionSheaf_pullback φ hF
  exact WeilConjectures.TraceFormula.Glue.res_bijective_of_closed_square φ i i' w hcomm F q
    (hi F hF q) (hw _ q) (hi' _ hFφ q)

end WeilConjectures.TraceFormula.Glue

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

local instance _root_.WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetCompact (A : Type) [CommRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    CompactSpace ↥(WeilConjectures.Etale.ShStalk.Ysh (WeilConjectures.TraceFormula.Glue.canonicalBC_t s) (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))) :=
  QuasiCompact.compactSpace_of_compactSpace (pullback.snd (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)) (WeilConjectures.Etale.ShStalk.tc (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)))

local instance _root_.WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetSeparated (A : Type) [CommRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    QuasiSeparatedSpace ↥(WeilConjectures.Etale.ShStalk.Ysh (WeilConjectures.TraceFormula.Glue.canonicalBC_t s) (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)) (WeilConjectures.Etale.ShStalk.tc (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)))


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_P1_phiY_good
    (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A]
    [Algebra K₀ A] [Algebra.FiniteType K₀ A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    WeilConjectures.TraceFormula.Proj.Good (WeilConjectures.Etale.ShStalk.phiY (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s) (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)) := by
  exact WeilConjectures.TraceFormula.Glue.good_of_closed_square
    (WeilConjectures.Etale.ShStalk.phiY (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s) (WeilConjectures.TraceFormula.Glue.canonicalBC_t s))
    (pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q (WeilConjectures.ProjLine.P1.π A) s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i s))
    (pullback.fst (WeilConjectures.TraceFormula.Glue.canonicalBC_q' (WeilConjectures.ProjLine.P1.π A) s) (WeilConjectures.TraceFormula.Glue.canonicalBC_i' s))
    (WeilConjectures.TraceFormula.Glue.canonicalBC_closedMap (WeilConjectures.ProjLine.P1.π A) s)
    (WeilConjectures.TraceFormula.Glue.canonicalBC_closedMap_comm (WeilConjectures.ProjLine.P1.π A) s)
    (WeilConjectures.TraceFormula.Glue.canonicalBC_P1_source_good K₀ A s)
    (WeilConjectures.TraceFormula.Glue.canonicalBC_target_fibre_good (WeilConjectures.ProjLine.P1.π A) s)
    (fun F q => WeilConjectures.TraceFormula.Glue.canonicalBC_closedFibre_res_bijective (WeilConjectures.ProjLine.P1.π A) s F q)


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_P1_phiY_res
    (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A]
    [Algebra K₀ A] [Algebra.FiniteType K₀ A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf (WeilConjectures.Etale.ShStalk.Ysh (WeilConjectures.TraceFormula.Glue.canonicalBC_t s ≫ WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s) (WeilConjectures.ProjLine.P1.π A)))
    (hF : WeilConjectures.Etale.HenselPair.IsTorsionSheaf F) (q : ℕ) :
    Function.Bijective (WeilConjectures.Etale.GabberAffine.res (WeilConjectures.Etale.ShStalk.phiY (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s) (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)) F q) :=
  WeilConjectures.TraceFormula.Glue.canonicalBC_P1_phiY_good K₀ A s F hF q

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetCompact
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetSeparated
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj

open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

local instance _root_.WeilConjectures.TraceFormula.Glue.canonicalBCSingleSourceCompact (A : Type) [CommRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    CompactSpace ↥(WeilConjectures.Etale.ShStalk.Ysh (WeilConjectures.TraceFormula.Glue.canonicalBC_t s ≫ WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s) (WeilConjectures.ProjLine.P1.π A)) :=
  QuasiCompact.compactSpace_of_compactSpace
    (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.Etale.ShStalk.tc (WeilConjectures.TraceFormula.Glue.canonicalBC_t s ≫ WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)))

local instance _root_.WeilConjectures.TraceFormula.Glue.canonicalBCSingleSourceSeparated (A : Type) [CommRing A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    QuasiSeparatedSpace ↥(WeilConjectures.Etale.ShStalk.Ysh (WeilConjectures.TraceFormula.Glue.canonicalBC_t s ≫ WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s) (WeilConjectures.ProjLine.P1.π A)) :=
  quasiSeparatedSpace_of_quasiSeparated
    (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.Etale.ShStalk.tc (WeilConjectures.TraceFormula.Glue.canonicalBC_t s ≫ WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)))


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_single_abelian_stalk_isIso
    (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A]
    [Algebra K₀ A] [Algebra.FiniteType K₀ A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (n : ℕ) [NeZero n] (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.ProjLine.P1 A) n) (q : ℕ) :
    IsIso ((Scheme.pointSmallEtale (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)).sheafFiber (A := Ab.{1}).map
      (WeilConjectures.Etale.higherDirectImageBaseChange (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s) q
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.ProjLine.P1 A) n).obj G))) := by
  apply WeilConjectures.TraceFormula.Glue.finitePoint_stalk_isIso_of_bijective_PhiBC
  apply WeilConjectures.TraceFormula.Glue.finitePoint_bijective_PhiBC_of_res
  exact WeilConjectures.TraceFormula.Glue.canonicalBC_P1_phiY_res K₀ A s _
    (WeilConjectures.Etale.P1BaseChange.isTorsionSheaf_pullback _ (WeilConjectures.TraceFormula.Glue.finitePoint_forget_isTorsion n G)) q

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetCompact
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetSeparated
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCSingleSourceCompact
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCSingleSourceSeparated
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine


set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.TraceFormula.Glue.canonicalBC_single_native_stalk_isIso
    (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A]
    [Algebra K₀ A] [Algebra.FiniteType K₀ A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.ProjLine.P1 A) n) (q : ℕ) :
    IsIso ((Scheme.pointSmallEtale (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)).sheafFiber (A := Ab.{1}).map
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n).map
        ((DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).map
          ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)
            (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
            (pullback.fst (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
            (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s)).app (WeilConjectures.CurveTrace.Trace.singlePlus n G))))) := by
  obtain ⟨e⟩ := WeilConjectures.TraceFormula.Glue.canonicalBC_single_stalk_arrowIso n A s G q
  have := WeilConjectures.TraceFormula.Glue.canonicalBC_single_abelian_stalk_isIso K₀ A s n G q
  simpa using (WeilConjectures.TraceFormula.Glue.isIso_map_of_arrowIso (𝟭 Ab.{1}) e)

end WeilConjectures.TraceFormula.Glue

end

end

section

attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetCompact
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCCancelTargetSeparated
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCSingleSourceCompact
attribute [local instance] WeilConjectures.TraceFormula.Glue.canonicalBCSingleSourceSeparated
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry FiniteFields.Etale ZeroObject

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine


set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

theorem _root_.solution
    (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A]
    [Algebra K₀ A] [Algebra.FiniteType K₀ A]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A))
    (G : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.ProjLine.P1 A) n) :
    IsIso ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)
      (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
      (pullback.fst (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
      (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s)).app (WeilConjectures.CurveTrace.Trace.singlePlus n G)) := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro q
  have hforget : IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n).map
      ((DerivedCategory.Plus.homologyFunctor _ q).map
        ((WeilConjectures.TraceFormula.Glue.derivedBaseChangeΛ n (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)
          (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
          (pullback.fst (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
          (WeilConjectures.TraceFormula.Glue.canonicalBC_H (WeilConjectures.ProjLine.P1.π A) s)).app (WeilConjectures.CurveTrace.Trace.singlePlus n G)))) := by
    apply WeilConjectures.TraceFormula.Glue.canonicalBC_identity_stalk_reflects_iso (WeilConjectures.TraceFormula.Glue.canonicalBC_κ s)
    rcases lt_or_ge q 0 with hq | hq
    · have h1 := WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus
        (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n (WeilConjectures.ProjLine.P1.π A) ⋙ WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))
        (WeilConjectures.CurveTrace.Trace.singlePlus n G) 0
      have h2 := WeilConjectures.TraceFormula.Glue.pullPlus_isGE (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (pullback.fst (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)))
        (WeilConjectures.CurveTrace.Trace.singlePlus n G) 0
      have h3 : ((WeilConjectures.TraceFormula.Additivity.pullPlus (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (pullback.fst (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))) ⋙
          (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s))).rightDerivedFunctorPlus).obj
            (WeilConjectures.CurveTrace.Trace.singlePlus n G)).IsGE 0 :=
        WeilConjectures.TraceFormula.Glue.isGE_rightDerivedPlus (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n (pullback.snd (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)))
          ((WeilConjectures.TraceFormula.Additivity.pullPlus (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (pullback.fst (WeilConjectures.ProjLine.P1.π A) (WeilConjectures.TraceFormula.Glue.canonicalBC_sκ s)))).obj
            (WeilConjectures.CurveTrace.Trace.singlePlus n G)) 0
      let Φ := (Scheme.pointSmallEtale (WeilConjectures.TraceFormula.Glue.canonicalBC_t s)).sheafFiber (A := Ab.{1})
      exact isIso_of_source_target_iso_zero _
        (Φ.map_isZero ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n).map_isZero
          (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q hq))).isoZero
        (Φ.map_isZero ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n).map_isZero
          (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 q hq))).isoZero
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = (m : ℤ) := ⟨q.toNat, by omega⟩
      exact WeilConjectures.TraceFormula.Glue.canonicalBC_single_native_stalk_isIso n K₀ A s G m
  exact isIso_of_fully_faithful (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor _ n) _

end WeilConjectures.TraceFormula.Glue

end

end
