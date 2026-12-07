-- Prove2me | Definitions.hex_52.hex_4b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexTriangles
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexTriangles
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:58:36.987484+00:00
-- url     : https://prove2.me/theorems/524b66e5-ddd2-5545-95d3-fb7c22cda893
-- title:
--   Removing the lowest term of a complex of sheaves killed by $n$ gives a short exact sequence of total Godement complexes and a distinguished triangle in the derived category of $\mathbb Z/n$-modules
-- statement:
--   Let $X$ be a scheme, $n$ a natural number, and $K$ a complex (indexed by $\mathbb Z$) of abelian sheaves on the small étale site of $X$ killed by $n$, an object of `CoefficientComplex.Category X n`; let $m$ be an integer. The morphism `CoefficientFiltration.bottomProjection K m` goes from $K$ to its term $K^m$ placed in degree $m$, and `CoefficientFiltration.next K m` is its kernel; they are defined when the terms of $K$ vanish below $m$. `totalFunctor` sends a complex killed by $n$ to the total complex of $\mathbb Z/n$-modules of global sections of its Godement resolutions, and `derivedFunctor` is its class in the derived category of $\mathbb Z/n$-modules.
--
--   - `CoefficientComplex.bottomObject`: $K^m$ placed in degree $m$, as an object of `Category X n`.
--
--   In the following declarations the terms of $K$ vanish below $m$.
--
--   - `CoefficientComplex.nextKilled`: the complex `next K m` is killed by $n$; `CoefficientComplex.nextObject`: it as an object of `Category X n`.
--   - `CoefficientComplex.filtrationShortComplex`: the short complex `nextObject` $\to K\to$ `bottomObject` formed by the kernel inclusion and the projection.
--   - `CoefficientComplex.lambdaFiltrationShortComplex`: its image under `totalFunctor`.
--   - `CoefficientComplex.lambdaFiltration_shortExact`: this short complex of complexes of $\mathbb Z/n$-modules is short exact.
--   - `CoefficientComplex.lambdaFiltrationTriangle`: the triangle of the derived category of $\mathbb Z/n$-modules attached to this short exact sequence (`DerivedCategory.triangleOfSES`).
--   - `CoefficientComplex.filtrationMiddleIso`: the isomorphism between the third vertex of the inverse rotation of this triangle and `derivedFunctor` of $K$; it is the identity.
--
--   **Formalization Note.** $X$ is in universe $0$, modules in universe $1$. The file does not state that the triangle is distinguished; this is a property of `DerivedCategory.triangleOfSES` in Mathlib. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[K.obj.IsStrictlyGE m]` is not a hypothesis of `bottomObject`.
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
import Definitions.hex_78.hex_ee.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltration
import Definitions.hex_37.hex_50.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexSequence
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 300000

variable (X : Scheme.{0}) (n : ℕ)

variable (K : WeilConjectures.CurveTrace.CoefficientComplex.Category X n) (m : ℤ) [K.obj.IsStrictlyGE m]

theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.nextKilled : n • 𝟙 (WeilConjectures.CurveTrace.CoefficientFiltration.next K.obj m) = 0 := by
  apply (cancel_mono (kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection K.obj m))).1
  calc
    (n • 𝟙 _) ≫ kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection K.obj m) =
        kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection K.obj m) ≫ (n • 𝟙 K.obj) := by simp
    _ = 0 ≫ kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection K.obj m) := by rw [K.property]; simp

def _root_.WeilConjectures.CurveTrace.CoefficientComplex.nextObject : WeilConjectures.CurveTrace.CoefficientComplex.Category X n := ⟨WeilConjectures.CurveTrace.CoefficientFiltration.next K.obj m, WeilConjectures.CurveTrace.CoefficientComplex.nextKilled X n K m⟩

def _root_.WeilConjectures.CurveTrace.CoefficientComplex.bottomObject : WeilConjectures.CurveTrace.CoefficientComplex.Category X n :=
  ⟨(CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) m).obj (K.obj.X m),
    WeilConjectures.CurveTrace.TorsionActions.mapKilled (CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) m) n
      (K.obj.X m) (WeilConjectures.CurveTrace.TorsionActions.mapKilled
        (HomologicalComplex.eval _ (ComplexShape.up ℤ) m) n K.obj K.property)⟩


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.filtrationShortComplex : ShortComplex (WeilConjectures.CurveTrace.CoefficientComplex.Category X n) :=
  ShortComplex.mk
    (ObjectProperty.homMk (kernel.ι (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection K.obj m)) : WeilConjectures.CurveTrace.CoefficientComplex.nextObject X n K m ⟶ K)
    (ObjectProperty.homMk (WeilConjectures.CurveTrace.CoefficientFiltration.bottomProjection K.obj m) : K ⟶ WeilConjectures.CurveTrace.CoefficientComplex.bottomObject X n K m)
    (by apply ObjectProperty.hom_ext; exact kernel.condition _)

def _root_.WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationShortComplex : ShortComplex (CochainComplex (ModuleCat.{1} (ZMod n)) ℤ) :=
  WeilConjectures.CurveTrace.CoefficientComplex.totalShortComplex X n (WeilConjectures.CurveTrace.CoefficientComplex.filtrationShortComplex X n K m)


theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltration_shortExact : (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationShortComplex X n K m).ShortExact := by
  apply WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor_shortExact
  change (WeilConjectures.CurveTrace.CoefficientFiltration.shortComplex K.obj m).ShortExact
  exact WeilConjectures.CurveTrace.CoefficientFiltration.shortExact K.obj m

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle : Triangle (DerivedCategory (ModuleCat.{1} (ZMod n))) :=
  DerivedCategory.triangleOfSES (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltration_shortExact X n K m)


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.filtrationMiddleIso : (WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle X n K m).invRotate.obj₃ ≅
    (WeilConjectures.CurveTrace.CoefficientComplex.derivedFunctor X n).obj K := by
  dsimp only [WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationTriangle, DerivedCategory.triangleOfSES,
    WeilConjectures.CurveTrace.CoefficientComplex.lambdaFiltrationShortComplex, WeilConjectures.CurveTrace.CoefficientComplex.totalShortComplex, WeilConjectures.CurveTrace.CoefficientComplex.filtrationShortComplex,
    WeilConjectures.CurveTrace.CoefficientComplex.derivedFunctor, Functor.comp_obj, WeilConjectures.CurveTrace.CoefficientComplex.totalFunctor]
  change DerivedCategory.Q.obj (WeilConjectures.CurveTrace.CoefficientComplex.lambdaTotal X n K) ≅
    DerivedCategory.Q.obj (WeilConjectures.CurveTrace.CoefficientComplex.lambdaTotal X n K)
  exact Iso.refl _

end WeilConjectures.CurveTrace.CoefficientComplex

end


