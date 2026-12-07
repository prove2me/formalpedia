-- Prove2me | Definitions.hex_d8.hex_60.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltrationSingles
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltrationSingles
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:06:37.996771+00:00
-- url     : https://prove2.me/theorems/d8602a37-a8a7-5928-b02e-779d4d2e88a5
-- title:
--   Among complexes of sheaves killed by $n$: the lowest term, the terms of the truncated complex, and a complex with a single nonzero term, identified with sheaves placed in a single degree
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `CoefficientComplex.Category X n` is the category of complexes (indexed by $\mathbb Z$) of abelian sheaves on the small étale site of $X$ killed by $n$, and `derivedFunctor X n` sends such a complex to the class, in the derived category of $\mathbb Z/n$-modules, of the total complex of global sections of its Godement resolutions. For a sheaf $F$ killed by $n$ and an integer $i$, `singleAtObject X n F hF i` is $F$ placed in degree $i$, as an object of this category. For an object $K$ whose terms vanish below $m$, `nextObject X n K m` is the kernel of the projection of $K$ onto $K^m$ placed in degree $m$, and `bottomObject X n K m` is $K^m$ placed in degree $m$.
--
--   - `CoefficientComplex.termKilled`: every term $K^i$ of an object $K$ is killed by $n$.
--   - `CoefficientComplex.singleAtMapIso`: an isomorphism $e\colon F\cong G$ of sheaves killed by $n$ gives an isomorphism between `singleAtObject` of $F$ and of $G$ in degree $i$.
--   - `CoefficientComplex.bottomSingleIso`: the isomorphism between `bottomObject X n K m` and `singleAtObject` of $K^m$ in degree $m$; it is the identity.
--   - `CoefficientComplex.nextSingleIso`: if the terms of $K$ vanish below $m$ and $m<i$, the isomorphism between `singleAtObject` of the term of degree $i$ of `nextObject` and `singleAtObject` of $K^i$, both in degree $i$, induced by `CoefficientFiltration.nextTermIso`.
--   - `CoefficientComplex.supportSingleIso`: if the terms of $K$ vanish below and above $m$, the isomorphism between $K$ and `singleAtObject` of $K^m$ in degree $m$.
--
--   **Formalization Note.** $X$ is in universe $0$. The compiled definition `bottomSingleIso` does not carry the hypothesis that the terms of $K$ vanish below $m$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[K.obj.IsStrictlyGE m]` is not a hypothesis of `bottomSingleIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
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
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.TotalComplexShift
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.RingTheory.Finiteness.Prod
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_d0.hex_28.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltrationSupport
import Definitions.hex_22.hex_0b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexSingleDegreeObjects
import Definitions.hex_52.hex_4b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexTriangles
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1000000

variable (X : Scheme.{0}) (n : ℕ)


theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.termKilled (K : WeilConjectures.CurveTrace.CoefficientComplex.Category X n) (i : ℤ) : n • 𝟙 (K.obj.X i) = 0 :=
  WeilConjectures.CurveTrace.TorsionActions.mapKilled (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)
    n K.obj K.property


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.singleAtMapIso {F G : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
    (hF : n • 𝟙 F = 0) (hG : n • 𝟙 G = 0) (i : ℤ) (e : F ≅ G) :
    WeilConjectures.CurveTrace.CoefficientComplex.singleAtObject X n F hF i ≅ WeilConjectures.CurveTrace.CoefficientComplex.singleAtObject X n G hG i :=
  ObjectProperty.isoMk _ ((CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) i).mapIso e)

variable (K : WeilConjectures.CurveTrace.CoefficientComplex.Category X n) (m : ℤ) [K.obj.IsStrictlyGE m]


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.bottomSingleIso : WeilConjectures.CurveTrace.CoefficientComplex.bottomObject X n K m ≅
    WeilConjectures.CurveTrace.CoefficientComplex.singleAtObject X n (K.obj.X m) (WeilConjectures.CurveTrace.CoefficientComplex.termKilled X n K m) m :=
  ObjectProperty.isoMk _ (Iso.refl _)


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.nextSingleIso (i : ℤ) (hi : m < i) :
    WeilConjectures.CurveTrace.CoefficientComplex.singleAtObject X n ((WeilConjectures.CurveTrace.CoefficientComplex.nextObject X n K m).obj.X i)
      (WeilConjectures.CurveTrace.CoefficientComplex.termKilled X n (WeilConjectures.CurveTrace.CoefficientComplex.nextObject X n K m) i) i ≅
    WeilConjectures.CurveTrace.CoefficientComplex.singleAtObject X n (K.obj.X i) (WeilConjectures.CurveTrace.CoefficientComplex.termKilled X n K i) i :=
  WeilConjectures.CurveTrace.CoefficientComplex.singleAtMapIso X n _ _ i (WeilConjectures.CurveTrace.CoefficientFiltration.nextTermIso K.obj m i hi)


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.supportSingleIso [K.obj.IsStrictlyLE m] : K ≅
    WeilConjectures.CurveTrace.CoefficientComplex.singleAtObject X n (K.obj.X m) (WeilConjectures.CurveTrace.CoefficientComplex.termKilled X n K m) m :=
  ObjectProperty.isoMk _ (WeilConjectures.CurveTrace.CoefficientFiltration.singleSupportIso K.obj m)

end WeilConjectures.CurveTrace.CoefficientComplex

end


