-- Prove2me | Definitions.hex_b4.hex_6c.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverMixed
-- name    : WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverMixed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:58.78905+00:00
-- url     : https://prove2.me/theorems/b46cd4d3-f468-5d60-a1ea-7283220e818b
-- title:
--   Powers of Frobenius, and deck transformations composed with them, on the geometric frame cover in its two descriptions
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a $k$-scheme, $U\subset X$ open, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P$. The geometric frame cover $P_{\bar k}=P\times_UU_{\bar k}$ is identified with $P\times_k\operatorname{Spec}\bar k$ by `frameTotalGeometricIso`; each carries a Frobenius automorphism and deck transformations.
--
--   - `Trace.FinalTwist.frameTotalGeometricIso_frobenius_pow`: for every $r$, the identification intertwines the $r$-th powers of the two Frobenius automorphisms.
--   - `Trace.FinalTwist.frameTotalGeometricIso_mixed`: for $g\in\operatorname{Aut}(M)$ and every $r$, the identification intertwines the products (deck transformation of $g$)$\cdot$(Frobenius)$^r$ on the two sides.
--
--   **Formalization Note.** Schemes, $k$, $M$ are in universe $0$. Products and powers are taken in the automorphism groups `Aut`. Both statements carry the hypothesis `Nat.card k = p ^ e`, for a natural number $e$, which the file includes explicitly; it does not appear in their conclusions.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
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
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Iterate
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_93.hex_f4.Def_WeilConjectures_CurveTrace_PerfectHomotopySquarePowers
import Definitions.hex_63.hex_e6.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverDeck
import Definitions.hex_a7.hex_a1.Def_WeilConjectures_CurveTrace_TraceCurveFinalTwistCoverFrobenius
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ParallelComponents.Comparison

namespace WeilConjectures.CurveTrace.Trace.FinalTwist

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type}
  [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)

include he in

theorem _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_frobenius_pow (r : ℕ) :
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom =
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom ≫
        (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p ^ r).hom := by
  have h₁ : (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom =
      (End.of (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R).hom) ^ r :=
    (Aut.toEnd (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R)).map_pow _ r
  have h₂ : (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p ^ r).hom =
      (End.of (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p).hom) ^ r :=
    (Aut.toEnd (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R))).map_pow _ r
  rw [h₁, h₂]
  exact WeilConjectures.CurveTrace.end_square_pow (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom _ _
    (WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_frobenius c U R p e he) r

include he in

theorem _root_.WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_mixed (g : WeilConjectures.CurveTrace.FrameCover.Group M) (r : ℕ) :
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd * WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom =
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom ≫
        (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck (U.ι ≫ c) R g.toAdd *
          WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p ^ r).hom := by
  change ((WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverFrobenius p c U R ^ r).hom ≫
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameCoverDeck c U R g.toAdd).hom) ≫ (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom =
    (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotalGeometricIso c U R).hom ≫
      ((WeilConjectures.CurveTrace.ParallelComponents.geometricFrameFrobenius (U.ι ≫ c) R p ^ r).hom ≫
        (WeilConjectures.CurveTrace.ParallelComponents.geometricFrameDeck (U.ι ≫ c) R g.toAdd).hom)
  rw [Category.assoc, WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_deck,
    reassoc_of% (WeilConjectures.CurveTrace.Trace.FinalTwist.frameTotalGeometricIso_frobenius_pow c U R p e he r)]

end WeilConjectures.CurveTrace.Trace.FinalTwist

end


