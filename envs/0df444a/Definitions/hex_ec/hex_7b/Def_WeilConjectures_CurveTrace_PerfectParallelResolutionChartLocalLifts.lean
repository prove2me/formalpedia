-- Prove2me | Definitions.hex_ec.hex_7b.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartLocalLifts
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartLocalLifts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:40.675491+00:00
-- url     : https://prove2.me/theorems/ec7b1b25-7ee7-57ec-8c30-7c9bf6e3e4d1
-- title:
--   Local lifts to cycles of a section of a cohomology sheaf of a complex of sheaves of $\mathbb Z/n$-modules, over a finite affine étale cover
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$, with its forgetful functor to abelian sheaves. Let $C$ be a cochain complex in `Sheaves X n` indexed by $\mathbb Z$ and $b$ an integer, with cycle sheaf $Z^b(C)$, cohomology sheaf $H^b(C)$ and projection $Z^b(C)\to H^b(C)$.
--
--   - `cycleProjection`: the morphism of abelian sheaves underlying $Z^b(C)\to H^b(C)$ (an abbreviation).
--   - `cycleProjection_epi`, `cycleProjection_locallySurjective`: it is an epimorphism and is locally surjective. Registered as instances.
--   - `CycleLiftData`: for an étale $X$-scheme $U$ and a section $s$ of $H^b(C)$ over $U$, the structure consisting of a finite family of étale $X$-schemes $V_i$ with maps $V_i\to U$, each $V_i$ affine, jointly surjective onto $U$, and of sections $z_i$ of $Z^b(C)$ over $V_i$ whose image in $H^b(C)(V_i)$ is the restriction of $s$.
--   - `nonemptyCycleLifts`: if $U$ is affine, such a structure exists.
--   - `localCycleLifts`: a chosen one, for $U$ affine.
--   - `localCycleLifts_finite`, `localCycleLifts_affine`: its index set is finite and its charts are affine. Registered as instances.
--
--   **Formalization Note.** Schemes are in universe $0$; the index type of a `CycleLiftData` is in `Type`. The choice in `localCycleLifts` is made by `Classical.choice`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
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
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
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
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_47.hex_aa.Def_WeilConjectures_Etale_QcqsFilteredColimit
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ} (C : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (b : ℤ)


abbrev _root_.WeilConjectures.CurveTrace.ResolutionChart.cycleProjection := (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (C.homologyπ b)

instance _root_.WeilConjectures.CurveTrace.ResolutionChart.cycleProjection_epi : Epi (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b) := by
  unfold WeilConjectures.CurveTrace.ResolutionChart.cycleProjection
  infer_instance

instance _root_.WeilConjectures.CurveTrace.ResolutionChart.cycleProjection_locallySurjective : Sheaf.IsLocallySurjective (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b) :=
  (Sheaf.isLocallySurjective_iff_epi' Ab.{1} (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b)).2 inferInstance


structure _root_.WeilConjectures.CurveTrace.ResolutionChart.CycleLiftData (U : X.Etale)
    (s : ToType (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)).obj.obj (op U))) where
  index : Type
  finite_index : Finite index
  chart : index → X.Etale
  arrow : ∀ i, chart i ⟶ U
  affine : ∀ i, IsAffine (chart i).left
  covers : ∀ x : U.left, ∃ i, x ∈ Set.range (arrow i).left
  cycle : ∀ i, ToType (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.cycles b)).obj.obj (op (chart i)))
  equation : ∀ i, (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b).hom.app (op (chart i)) (cycle i) =
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)).obj.map (arrow i).op s

variable (U : X.Etale)
    (s : ToType (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)).obj.obj (op U)))


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.nonemptyCycleLifts [IsAffine U.left] : Nonempty (WeilConjectures.CurveTrace.ResolutionChart.CycleLiftData C b U s) := by
  obtain ⟨I, hI, W, f, hW, hf, hcover⟩ :=
    WeilConjectures.Etale.FilteredColim.exists_affine_refinement
      (Presheaf.imageSieve_mem (FiniteFields.Etale.smallEtaleSiteTopology X) (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b).hom s)
  exact ⟨⟨I, hI, W, f, hW, hcover,
    fun i => Presheaf.localPreimage (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b).hom s (f i) (hf i),
    fun i => Presheaf.app_localPreimage (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b).hom s (f i) (hf i)⟩⟩


def _root_.WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts [IsAffine U.left] : WeilConjectures.CurveTrace.ResolutionChart.CycleLiftData C b U s :=
  Classical.choice (WeilConjectures.CurveTrace.ResolutionChart.nonemptyCycleLifts C b U s)

variable [IsAffine U.left]

instance _root_.WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts_finite : Finite (WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts C b U s).index :=
  (WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts C b U s).finite_index

instance _root_.WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts_affine (i : (WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts C b U s).index) :
    IsAffine ((WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts C b U s).chart i).left := (WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts C b U s).affine i

end WeilConjectures.CurveTrace.ResolutionChart

end


