-- Prove2me | Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
-- name    : WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:28.549839+00:00
-- url     : https://prove2.me/theorems/1c39758a-9052-5d3e-b138-da13d6881822
-- title:
--   The reduced ideal of the complement of an open subscheme is preserved by an automorphism extending an automorphism of the open
-- statement:
--   Let $j\colon U\to C$ be an open immersion of schemes, $a$ an automorphism of $U$ and $b$ an automorphism of $C$ with $j\,;b=a\,;j$.
--
--   - `mixedBoundaryIdeal`: the ideal sheaf of $C$ of functions vanishing on the closed complement of the image of $j$ (the vanishing ideal of that closed subset).
--   - `mixedBoundary_image_complement`, `mixedBoundary_inverse_image_complement`: $b$ and $b^{-1}$ map the complement of the image of $j$ onto itself.
--   - `mixedBoundaryIdeal_map`, `mixedBoundaryIdeal_inverse_map`: the image of this ideal sheaf under $b$, and under $b^{-1}$, is itself.
--
--   All declarations are in the namespace `Trace.MixedComponentAutomorphism`.
--
--   **Formalization Note.** Schemes are in universe $0$. Ideal sheaves are Mathlib's `Scheme.IdealSheafData`, with `map` the image along a morphism. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(h : j ≫ b.hom = a.hom ≫ j)` is not a hypothesis of `mixedBoundaryIdeal`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Funext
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
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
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
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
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
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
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
import Definitions.hex_5d.hex_9b.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryOpenImage
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

variable {U C : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j]
  (a : Aut U) (b : Aut C) (h : j ≫ b.hom = a.hom ≫ j)


def _root_.WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal : C.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(Set.range j)ᶜ, j.isOpenEmbedding.isOpen_range.isClosed_compl⟩

include h


theorem _root_.WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_image_complement : b.hom '' (Set.range j)ᶜ = (Set.range j)ᶜ := by
  have hb : Function.Bijective b.hom := (Scheme.homeoOfIso b).bijective
  rw [Set.image_compl_eq hb, WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_open_image j a b h]


theorem _root_.WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_inverse_image_complement : b.inv '' (Set.range j)ᶜ = (Set.range j)ᶜ := by
  have hb : Function.Bijective b.inv := (Scheme.homeoOfIso b.symm).bijective
  rw [Set.image_compl_eq hb, WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_inverse_open_image j a b h]


theorem _root_.WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_map : (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).map b.hom = WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j := by
  unfold WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext x
  change x ∈ closure (b.hom '' (Set.range j)ᶜ) ↔ x ∈ (Set.range j)ᶜ
  rw [WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_image_complement j a b h, j.isOpenEmbedding.isOpen_range.isClosed_compl.closure_eq]


theorem _root_.WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_inverse_map : (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).map b.inv = WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j := by
  unfold WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal
  rw [Scheme.IdealSheafData.map_vanishingIdeal]
  congr 1
  ext x
  change x ∈ closure (b.inv '' (Set.range j)ᶜ) ↔ x ∈ (Set.range j)ᶜ
  rw [WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_inverse_image_complement j a b h, j.isOpenEmbedding.isOpen_range.isClosed_compl.closure_eq]

end WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

end


