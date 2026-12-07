-- Prove2me | Definitions.hex_23.hex_7f.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTorBase
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartTorBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:49:01.264721+00:00
-- url     : https://prove2.me/theorems/237f7409-ddd8-5496-a656-7fc85f2373f9
-- title:
--   A complex of $\mathbb Z/n$-sheaves with stalks of Tor-amplitude in $[a,a]$ and constructible $H^a$ is isomorphic in the derived category to a constructible sheaf with flat stalks placed in degree $a$
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. Sheaves of $\mathbb Z/n$-modules are taken on the small étale site of $X$ and form the category `Coefficients.Sheaves X n`; `Coefficients.forgetFunctor` sends such a sheaf to its underlying abelian sheaf. A sheaf is constructible torsion if its underlying abelian sheaf satisfies `IsConstructibleTorsion`. A complex $K$ of sheaves of $\mathbb Z/n$-modules with cohomology zero above an integer `bound` satisfies `StalkHasTorAmplitude n K bound a b` if, for every separably closed field $\Omega$ and every geometric point $s\colon\operatorname{Spec}\Omega\to X$, the class of the complex of stalks $K_s$ has Tor-amplitude in $[a,b]$ in the sense of `ModuleHasTorAmplitude`.
--
--   The file contains one theorem.
--
--   - `ResolutionChart.exists_flatResolution_width_zero`: let $C$ be a complex of sheaves of $\mathbb Z/n$-modules with cohomology zero above `bound`, such that $H^a(C)$ is constructible torsion and `StalkHasTorAmplitude n C bound a a`. Then there is a complex $P$ whose terms vanish below and above degree $a$, whose terms are all constructible torsion and have flat stalks (`FlatStalks`), and whose class in the derived category of sheaves of $\mathbb Z/n$-modules is isomorphic to the class of $C$.
--
--   **Formalization Note.** $X$ is in universe $0$. No hypothesis on $X$ or on $n$ is made. The existence of the isomorphism is stated as `Nonempty`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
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
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_3b.hex_40.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorConcentration
import Definitions.hex_ea.hex_84.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorSheafWidthZero
import Definitions.hex_26.hex_c4.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartConcentrated
import Definitions.hex_63.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFlatOperations
import Definitions.hex_65.hex_c7.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTorConcentrated
import Definitions.hex_8e.hex_eb.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorIntrinsic
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients HomologicalComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.exists_flatResolution_width_zero
    (C : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (bound a : ℤ) [C.IsLE bound]
    (hC : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology a)))
    (hTor : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.StalkHasTorAmplitude n C bound a a) :
    ∃ P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ,
      P.IsStrictlyGE a ∧ P.IsStrictlyLE a ∧
      (∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (P.X i))) ∧
      (∀ i, WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (P.X i)) n (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (P.X i))) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj C) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_isGE n C bound a a hTor
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_isLE n C bound a a hTor
  let K := DerivedCategory.Q.obj C
  let e := (DerivedCategory.homologyFunctorFactors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).app C
  have hc : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)) :=
    (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso e)).mpr hC
  have hf : WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) a).obj K)) :=
    WeilConjectures.CurveTrace.ResolutionChart.coefficientFlatStalks_of_iso e
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_width_zero_flatStalks n C bound a hTor)
  exact ⟨WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex K a, WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_strictlyGE K a,
    WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_strictlyLE K a, WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_term_constructible K a hc,
    WeilConjectures.CurveTrace.ResolutionChart.concentratedComplex_term_flatStalks K a hf, ⟨WeilConjectures.CurveTrace.ResolutionChart.torWidthZeroComparison C bound a hTor⟩⟩

end WeilConjectures.CurveTrace.ResolutionChart

end


