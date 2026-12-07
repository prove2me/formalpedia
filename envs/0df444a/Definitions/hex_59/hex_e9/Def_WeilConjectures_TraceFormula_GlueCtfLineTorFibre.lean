-- Prove2me | Definitions.hex_59.hex_e9.Def_WeilConjectures_TraceFormula_GlueCtfLineTorFibre
-- name    : WeilConjectures_TraceFormula_GlueCtfLineTorFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:14:26.206568+00:00
-- url     : https://prove2.me/theorems/59e98c9d-871c-5793-971a-f4b43bef2ef4
-- title:
--   Over a separably closed field: the fibre of a pushforward of $\mathbb Z/n$-sheaves as global sections, a derived version under the hypotheses stated below, and independence of the geometric point
-- statement:
--   Let $n\ne0$ be a natural number. Sheaves of $\mathbb Z/n$-modules are taken on small étale sites; `coefficientPullback` and `coefficientPushforward` are pullback and pushforward of such sheaves, `nativeSections` is global sections, and $R\Lambda$ (`RΛ n p`) is the right derived functor of pushforward along $p$ on bounded-below derived categories.
--
--   - `TraceFormula.Glue.coefAdjTor`: for a morphism of schemes $f\colon Y\to X$, the adjunction between `coefficientPullback n f` and `coefficientPushforward n f`.
--   - `TraceFormula.Glue.pushFiberSectionsIso`: for a separably closed field $\Omega$ and a morphism $p\colon Y\to\operatorname{Spec}\Omega$, a natural isomorphism between pushforward along $p$ followed by the fibre functor at the identity point of $\operatorname{Spec}\Omega$, and `nativeSections Y n`.
--   - `TraceFormula.Glue.stalk_rightDerived_sections_iso`: suppose moreover $Y$ Noetherian, and let $L$ be an object of the bounded-below derived category of sheaves of $\mathbb Z/n$-modules on $Y$, with cohomology zero above `bound`, satisfying `DerivedStalkHasTorAmplitude` for integers $a$, $a'$. This is an isomorphism, in the derived category of $\mathbb Z/n$-modules, between the derived fibre at the identity point of $R\Lambda(L)$ and `nativeOriginalDerivedSections` of $L$.
--   - `TraceFormula.Glue.isIso_fiberPrecomp`: for separably closed fields $\Omega$, $K$ and a morphism $\sigma\colon\operatorname{Spec}K\to\operatorname{Spec}\Omega$, the natural transformation between the fibre functors on étale $\operatorname{Spec}\Omega$-schemes of the points $\mathrm{id}$ and $\sigma$, induced by $\sigma$, is an isomorphism.
--   - `TraceFormula.Glue.sheafFiberPrecompIso`: the resulting isomorphism between the fibre functors on sheaves of $\mathbb Z/n$-modules at the points $\sigma$ and $\mathrm{id}$ of $\operatorname{Spec}\Omega$.
--   - `TraceFormula.Glue.torFibrePointAdditive`: a local instance, additivity of the fibre functor of a point with values in $\mathbb Z/n$-modules.
--
--   **Formalization Note.** Schemes are in universe $0$, fields in `Type`. The file declares a perfect field $K_0$ and a finitely generated $K_0$-algebra as variables and includes $K_0$; the last two compiled declarations carry $K_0$ and its perfectness as unused arguments, the others do not. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[NeZero n]` is not a hypothesis of `pushFiberSectionsIso`, `coefAdjTor`, `stalk_rightDerived_sections_iso`, `sheafFiberPrecompIso`; `[Algebra.FiniteType K₀ A]` is not a hypothesis of `isIso_fiberPrecomp`, `sheafFiberPrecompIso`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.Basic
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
import Mathlib.RingTheory.AdicCompletion.Noetherian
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
import Mathlib.RingTheory.MvPowerSeries.Inverse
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
import Mathlib.RingTheory.Unramified.Field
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
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_53.hex_03.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeInjectives
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_3d.hex_e7.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexNativeResolution
import Definitions.hex_ec.hex_e3.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartDerivedConcentration
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
import Definitions.hex_bf.hex_d2.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedBounds
import Definitions.hex_ed.hex_c6.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedTorInput
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_7f.hex_a2.Def_WeilConjectures_Etale_ProperBaseChangeSepClosed
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_e4.hex_00.Def_WeilConjectures_TraceFormula_AdditivityStalk
import Definitions.hex_3f.hex_fc.Def_WeilConjectures_TraceFormula_GlueCtfClosed
import Definitions.hex_35.hex_b0.Def_WeilConjectures_TraceFormula_GlueCtfLineCompare
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject Opposite

open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

local instance _root_.WeilConjectures.TraceFormula.Glue.torFibrePointAdditive {Y : Scheme.{0}}
    (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology Y)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

section P1

variable (K₀ : Type) [Field K₀] [PerfectField K₀] (A : Type) [CommRing A] [Algebra K₀ A]
  [Algebra.FiniteType K₀ A]

include K₀


def _root_.WeilConjectures.TraceFormula.Glue.pushFiberSectionsIso {Ω : Type} [Field Ω] [IsSepClosed Ω] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of Ω)) :
    WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n p ⋙
        (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := ModuleCat.{1} (ZMod n)) ≅
      WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n :=
  let Φ := Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))
  let sepIso : WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Spec (.of Ω)) ≅
      Φ.sheafFiber (A := Ab.{1}) :=
    NatIso.ofComponents (fun G ↦ WeilConjectures.CurveTrace.sepClosedGlobalFibreIso Ω G)
      (fun b ↦ WeilConjectures.CurveTrace.sepClosedGlobalFibreIso_naturality Ω b)
  WeilConjectures.CurveTrace.FrameClass.DerivedLocal.liftModuleNatIso n
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n p)
        (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkForgetIso n Φ).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n p) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n)
        (Functor.isoWhiskerLeft (FiniteFields.Etale.smallEtalePushforward p) sepIso.symm ≪≫
          WeilConjectures.TraceFormula.Proj.sectionsPushforwardIso p) ≪≫
      (WeilConjectures.CurveTrace.CoefficientComplex.nativeSectionsForgetToHomIso Y n).symm)


def _root_.WeilConjectures.TraceFormula.Glue.coefAdjTor {X Y : Scheme.{0}} (f : Y ⟶ X) :
    WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n f ⊣ WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n f :=
  (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction f).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n))
    (Functor.FullyFaithful.ofFullyFaithful (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n))
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n f).symm (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n f).symm


def _root_.WeilConjectures.TraceFormula.Glue.stalk_rightDerived_sections_iso {Ω : Type} [Field Ω] [IsSepClosed Ω] {Y : Scheme.{0}}
    [IsNoetherian Y] (p : Y ⟶ Spec (.of Ω)) {L : DerivedCategory.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n)}
    (bound a a' : ℤ) [(DerivedCategory.Plus.ι.obj L).IsLE bound]
    (hT : WeilConjectures.CurveTrace.ResolutionChart.DerivedStalkHasTorAmplitude (DerivedCategory.Plus.ι.obj L) bound a a') :
    (WeilConjectures.CurveTrace.ResolutionChart.derivedPointFunctor n (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω))))).obj
        (DerivedCategory.Plus.ι.obj ((WeilConjectures.TraceFormula.Glue.RΛ n p).obj L)) ≅
      DerivedCategory.Plus.ι.obj
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeOriginalDerivedSections (DerivedCategory.Plus.ι.obj L)
          bound a a' hT) :=
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber (A := ModuleCat.{1} (ZMod n))
  (WeilConjectures.TraceFormula.Glue.rightDerivedPlusIsoOfExactGen Φ ((WeilConjectures.TraceFormula.Glue.RΛ n p).obj L)).symm ≪≫
    DerivedCategory.Plus.ι.mapIso
      (WeilConjectures.TraceFormula.Additivity.rightDerivedCompIso' (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n p) Φ
        (WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n) (WeilConjectures.TraceFormula.Glue.pushFiberSectionsIso n p)
        (fun I hI ↦ (WeilConjectures.TraceFormula.Glue.coefAdjTor n p).map_injective I hI) L) ≪≫
    DerivedCategory.Plus.ι.mapIso ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections Y n).rightDerivedFunctorPlus.mapIso
      (DerivedCategory.Plus.ι.preimageIso
        (WeilConjectures.CurveTrace.ResolutionChart.derivedTorPlusIso (DerivedCategory.Plus.ι.obj L) bound a a' hT)).symm)


theorem _root_.WeilConjectures.TraceFormula.Glue.isIso_fiberPrecomp {Ω : Type} [Field Ω] [IsSepClosed Ω] {K : Type} [Field K]
    [IsSepClosed K] (σ : Spec (.of K) ⟶ Spec (.of Ω)) :
    IsIso (Functor.whiskerLeft (Scheme.Etale.forget (Spec (.of Ω)))
      (coyoneda.map (Over.homMk σ (Category.comp_id σ) : Over.mk σ ⟶ Over.mk (𝟙 (Spec (.of Ω)))).op)) := by
  have hΩ : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  have hK : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  rw [NatTrans.isIso_iff_isIso_app]
  intro V
  have := V.prop
  rw [isIso_iff_bijective]
  refine ⟨fun u₁ u₂ h ↦ ?_, fun v ↦ ?_⟩
  · apply Over.OverMorphism.ext
    refine WeilConjectures.Etale.ProperBaseChange.hom_ext_of_etale_of_isSepClosed V.hom _ _ ?_ ?_
    · exact (Over.w u₁).trans (Over.w u₂).symm
    · have h' := congrArg (fun w : Over.mk σ ⟶ (Scheme.Etale.forget _).obj V ↦
        w.left (default : Spec (.of K))) h
      change (σ ≫ u₁.left) default = (σ ≫ u₂.left) default at h'
      rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Subsingleton.elim (σ default) default] at h'
  · obtain ⟨l, hl, hx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom (𝟙 _)
      (v.left (default : Spec (.of K))) (Subsingleton.elim (α := Spec (.of Ω)) _ _)
    refine ⟨Over.homMk l (by simpa using hl), ?_⟩
    apply Over.OverMorphism.ext
    change σ ≫ l = v.left
    refine WeilConjectures.Etale.ProperBaseChange.hom_ext_of_etale_of_isSepClosed V.hom _ _ ?_ ?_
    · rw [Category.assoc, hl, Category.comp_id]
      exact (Over.w v).symm
    · rw [Scheme.Hom.comp_apply, Subsingleton.elim (σ default) default]
      exact hx


def _root_.WeilConjectures.TraceFormula.Glue.sheafFiberPrecompIso {Ω : Type} [Field Ω] [IsSepClosed Ω] {K : Type} [Field K]
    [IsSepClosed K] (σ : Spec (.of K) ⟶ Spec (.of Ω)) :
    (Scheme.pointSmallEtale σ).sheafFiber (A := ModuleCat.{1} (ZMod n)) ≅
      (Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))).sheafFiber :=
  have := WeilConjectures.TraceFormula.Glue.isIso_fiberPrecomp K₀ σ
  WeilConjectures.Etale.sheafFiberIsoOfIso (WeilConjectures.Etale.pointIsoOfFiberIso _ _ (asIso (Functor.whiskerLeft
    (Scheme.Etale.forget (Spec (.of Ω)))
      (coyoneda.map (Over.homMk σ (Category.comp_id σ) : Over.mk σ ⟶ Over.mk (𝟙 (Spec (.of Ω)))).op))).symm)

end P1

end WeilConjectures.TraceFormula.Glue

end


