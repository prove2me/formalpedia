-- Prove2me | Definitions.hex_9d.hex_65.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFiniteSums
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartFiniteSums
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:27.072476+00:00
-- url     : https://prove2.me/theorems/9d654de8-aeae-5d7b-96f6-1f582852c9f8
-- title:
--   Finite direct sums of free sheaves of $\mathbb Z/n$-modules on étale objects: constructibility and free stalks
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the abelian category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$; complexes are cochain complexes in it indexed by $\mathbb Z$, and $Q$ is the localization functor to the derived category. For an étale $X$-scheme $U$, the generator of $U$ is the free sheaf of $\mathbb Z/n$-modules on $U$ (`coefficientGenerator U n`). Let $(U_i)_{i\in I}$ be a finite family of étale $X$-schemes.
--
--   - `preservesFiniteBiproductLarge`: an additive functor between preadditive categories preserves the biproduct of any finite family.
--   - `coefficientSum`: the direct sum over $i$ of the generators of the $U_i$.
--   - `coefficientSumForgetIso`: its underlying abelian sheaf is isomorphic to the direct sum of the underlying abelian sheaves.
--   - `coefficientSum_constructible`: if $X$ is locally Noetherian, every $U_i$ is affine and $n\neq0$, the underlying abelian sheaf of `coefficientSum` is constructible torsion.
--   - `coefficientSumFibreIso`, `coefficientSumFibreAddEquiv`, `coefficientSumFibreLinearEquiv`: for a point $\Phi$ of the small étale site, the fibre of `coefficientSum` at $\Phi$ is the product of the fibres of the generators, as an isomorphism of abelian groups, an additive bijection, and a $\mathbb Z/n$-linear isomorphism.
--   - `coefficientSum_fibre_free`: this fibre is a free $\mathbb Z/n$-module.
--   - `coefficientSum_flatStalks`: `coefficientSum` has flat stalks. All declarations are in the namespace `ResolutionChart`.
--
--   **Formalization Note.** Schemes are in universe $0$; the index type $I$ is in universe $1$. Three local instances provide finite biproducts and additivity of the fibre functor. The file also declares the local instances `finiteSumsAbFiniteBiproducts`, `finiteSumsFiniteBiproducts`, `perfectParallelResolutionChartFiniteSumsAdditive`, not named above.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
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
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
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
import Mathlib.CategoryTheory.Abelian.Transfer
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
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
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
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_48.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFlatStalks
import Definitions.hex_7f.hex_99.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartCoefficients
import Definitions.hex_f4.hex_69.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartShriek
import Definitions.hex_08.hex_6e.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartStalks
import Definitions.hex_bb.hex_52.Def_WeilConjectures_CurveTrace_PerfectResolutionChartBasic
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.flatStalks_fibre_additive

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.preservesFiniteBiproductLarge {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive]
    {J : Type*} [Finite J] (f : J → A) : PreservesBiproduct f F := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact ⟨fun {b} hb => ⟨((F.mapBicone b).whiskerIsBilimitIff e).toFun
    (isBilimitOfPreserves F ((b.whiskerIsBilimitIff e).invFun hb))⟩⟩

variable {X : Scheme.{0}} {I : Type 1} [Finite I] (U : I → X.Etale) (n : ℕ)

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.finiteSumsAbFiniteBiproducts : HasFiniteBiproducts (FiniteFields.Etale.SmallEtaleAbelianSheaf X) := Abelian.hasFiniteBiproducts

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.finiteSumsFiniteBiproducts : HasFiniteBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) := Abelian.hasFiniteBiproducts


def _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSum : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n := ⨁ fun i => WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (U i) n

def _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSumForgetIso : (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n) ≅
    ⨁ fun i => WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n := by
  letI := WeilConjectures.CurveTrace.ResolutionChart.preservesFiniteBiproductLarge (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n) (fun i => WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (U i) n)
  exact Functor.mapBiproduct (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n) (fun i => WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (U i) n)


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSum_constructible [IsLocallyNoetherian X]
    [∀ i, IsAffine (U i).left] [NeZero n] :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)) :=
  (FiniteFields.Etale.isConstructibleTorsion_iso (WeilConjectures.CurveTrace.ResolutionChart.coefficientSumForgetIso U n)).mpr
    (WeilConjectures.Etale.TorsionColim.isConstructibleTorsion_biproduct _ (fun i => WeilConjectures.CurveTrace.ResolutionChart.constructible (U i) n))

variable (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology X))

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.perfectParallelResolutionChartFiniteSumsAdditive : (Φ.sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _


def _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSumFibreIso :
    (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)) ≅
      ∏ᶜ fun i => (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n) := by
  letI := WeilConjectures.CurveTrace.ResolutionChart.preservesFiniteBiproductLarge (Φ.sheafFiber (A := Ab.{1})) (fun i => WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)
  exact Φ.sheafFiber.mapIso (WeilConjectures.CurveTrace.ResolutionChart.coefficientSumForgetIso U n) ≪≫
    Functor.mapBiproduct Φ.sheafFiber (fun i => WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n) ≪≫ biproduct.isoProduct _


def _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSumFibreAddEquiv :
    (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)) ≃+
      (∀ i, (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) :=
  (WeilConjectures.CurveTrace.ResolutionChart.coefficientSumFibreIso U n Φ).addCommGroupIsoToAddEquiv.trans
    { toEquiv := Concrete.productEquiv (fun i => (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n))
      map_add' x y := by
        funext i
        change Concrete.productEquiv (fun i => (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) (x + y) i =
          Concrete.productEquiv (fun i => (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) x i +
          Concrete.productEquiv (fun i => (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) y i
        simp only [Concrete.productEquiv_apply_apply]
        exact map_add (Pi.π (fun i => (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) i).hom x y }


def _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSumFibreLinearEquiv :
    let B := (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n))
    letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
      (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)))
    letI (i : I) := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n
      ((Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n))
      (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.ResolutionChart.killed (U i) n))
    B ≃ₗ[ZMod n] (∀ i, (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) := by
  let B := (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)))
  letI (i : I) := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n
    ((Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n))
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.ResolutionChart.killed (U i) n))
  let e := WeilConjectures.CurveTrace.ResolutionChart.coefficientSumFibreAddEquiv U n Φ
  exact { toAddEquiv := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSum_fibre_free :
    let B := (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n))
    letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
      (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)))
    Module.Free (ZMod n) B := by
  classical
  let B := (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)))
  letI (i : I) := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n
    ((Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n))
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.ResolutionChart.killed (U i) n))
  letI (i : I) : Module.Free (ZMod n) ((Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) :=
    WeilConjectures.CurveTrace.ResolutionChart.fibre_free (U i) Φ n
  letI : Fintype I := Fintype.ofFinite I
  letI : Module.Free (ZMod n) (∀ i, (Φ.sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.ResolutionChart.generator (U i) n)) :=
    Module.Free.of_equiv (DFinsupp.linearEquivFunOnFintype (R := ZMod n))
  exact Module.Free.of_equiv (WeilConjectures.CurveTrace.ResolutionChart.coefficientSumFibreLinearEquiv U n Φ).symm


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientSum_flatStalks :
    WeilConjectures.CurveTrace.FlatStalks ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)) n
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)) := by
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let B := (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n))
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled Φ.sheafFiber n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n (WeilConjectures.CurveTrace.ResolutionChart.coefficientSum U n)))
  letI : Module.Free (ZMod n) B := WeilConjectures.CurveTrace.ResolutionChart.coefficientSum_fibre_free U n Φ
  infer_instance

end WeilConjectures.CurveTrace.ResolutionChart

end


