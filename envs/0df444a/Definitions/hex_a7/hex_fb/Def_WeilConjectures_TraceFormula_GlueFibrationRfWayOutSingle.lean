-- Prove2me | Definitions.hex_a7.hex_fb.Def_WeilConjectures_TraceFormula_GlueFibrationRfWayOutSingle
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfWayOutSingle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:58:14.304614+00:00
-- url     : https://prove2.me/theorems/a7fb8e1d-89a5-583b-867f-5c81c511708b
-- title:
--   Underlying abelian complexes of pushforwards and pullbacks of complexes of sheaves of $\mathbb Z/n$-modules
-- statement:
--   Let $n$ be a natural number and consider a cartesian square of schemes with $g\colon X\to Y$, $\pi\colon Y'\to Y$, $g'\colon X'\to Y'$, $\pi'\colon X'\to X$. Sheaves of $\mathbb Z/n$-modules on small étale sites have underlying abelian sheaves, and pullback and pushforward are compatible with forgetting.
--
--   - `forgetChi`: for bounded-below complexes $L$ on $X$, $J$ on $X'$ of sheaves of $\mathbb Z/n$-modules and a morphism $\psi\colon\pi'^*L\to J$, the induced morphism from $\pi'^*$ of the abelian complex underlying $L$ to the abelian complex underlying $J$.
--   - `forgetSourceIso`: the isomorphism between the abelian complex underlying $\pi^*g_*L$ and $\pi^*g_*$ of the abelian complex underlying $L$.
--   - `forgetTargetIso`: the isomorphism between the abelian complex underlying $g'_*J$ and $g'_*$ of the abelian complex underlying $J$. All declarations are in the namespace `TraceFormula.Glue`.
--
--   **Formalization Note.** Schemes are in universe $0$. The cartesian square is a declared variable; the three definitions use only its morphisms.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_2a.hex_23.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforward
import Definitions.hex_87.hex_6d.Def_WeilConjectures_TraceFormula_AdditivityRestLoc
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace


set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {X Y X' Y' : Scheme.{0}} (g : X ⟶ Y) (π : Y' ⟶ Y) (g' : X' ⟶ Y') (π' : X' ⟶ X)
  (H : IsPullback π' g' g π)

set_option backward.isDefEq.respectTransparency false in

def _root_.WeilConjectures.TraceFormula.Glue.forgetChi (L : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) (J : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X' n))
    (ψ : (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π').mapCochainComplexPlus.obj L ⟶ J) :
    ((FiniteFields.Etale.smallEtalePullback π').mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj) ⟶
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj J.obj where
  f k := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π').inv.app (L.obj.X k) ≫ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X' n).map (ψ.hom.f k)
  comm' i j _ := by
    have h1 := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π').inv.naturality (L.obj.d i j)
    have h2 := ψ.hom.comm i j
    have key : ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π').inv.app (L.obj.X i) ≫
        (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X' n).map (ψ.hom.f i)) ≫ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X' n).map (J.obj.d i j) =
        (FiniteFields.Etale.smallEtalePullback π').map ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (L.obj.d i j)) ≫
          (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π').inv.app (L.obj.X j) ≫
            (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X' n).map (ψ.hom.f j) := by
      rw [Category.assoc, ← Functor.map_comp, h2, Functor.map_comp]
      exact ((reassoc_of% h1) _).symm
    exact key

set_option backward.isDefEq.respectTransparency false in

def _root_.WeilConjectures.TraceFormula.Glue.forgetSourceIso (L : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g ⋙ WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L.obj) ≅
      ((FiniteFields.Etale.smallEtalePushforward g ⋙ FiniteFields.Etale.smallEtalePullback π).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π).app _ ≪≫
      (FiniteFields.Etale.smallEtalePullback π).mapIso ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n g).app (L.obj.X k)))
    (fun i j _ ↦ by
      have h1 := (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π).hom.naturality
        ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).map (L.obj.d i j))
      have h2 := (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n g).hom.naturality (L.obj.d i j)
      simp only [Functor.comp_map] at h1 h2
      have key : ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π).hom.app
            ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).obj (L.obj.X i)) ≫
          (FiniteFields.Etale.smallEtalePullback π).map ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n g).hom.app
            (L.obj.X i))) ≫
          (FiniteFields.Etale.smallEtalePullback π).map ((FiniteFields.Etale.smallEtalePushforward g).map
            ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (L.obj.d i j))) =
          (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).map ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n π).map
            ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).map (L.obj.d i j))) ≫
          (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n π).hom.app
            ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g).obj (L.obj.X j)) ≫
          (FiniteFields.Etale.smallEtalePullback π).map ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n g).hom.app
            (L.obj.X j)) := by
        rw [reassoc_of% h1, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h2]
      exact key)

set_option backward.isDefEq.respectTransparency false in

def _root_.WeilConjectures.TraceFormula.Glue.forgetTargetIso (J : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X' n)) :
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforward n g').mapHomologicalComplex (ComplexShape.up ℤ)).obj J.obj) ≅
      ((FiniteFields.Etale.smallEtalePushforward g').mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X' n).mapHomologicalComplex (ComplexShape.up ℤ)).obj J.obj) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n g').app (J.obj.X k))
    (fun i j _ ↦ ((WeilConjectures.CurveTrace.CoefficientFibre.coefficientPushforwardForgetIso n g').hom.naturality (J.obj.d i j)).symm)

end WeilConjectures.TraceFormula.Glue

end


