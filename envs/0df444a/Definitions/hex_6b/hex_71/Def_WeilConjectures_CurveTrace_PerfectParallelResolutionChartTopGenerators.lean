-- Prove2me | Definitions.hex_6b.hex_71.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopGenerators
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopGenerators
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:26.767494+00:00
-- url     : https://prove2.me/theorems/6b71b4b0-41c1-548a-adcc-1d868f76a447
-- title:
--   A finite sum of free sheaves on affine étale objects mapping onto a constructible cohomology sheaf of a complex, through its cycles
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the abelian category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$; complexes are cochain complexes in it indexed by $\mathbb Z$, and $Q$ is the localization functor to the derived category. For an étale $X$-scheme $U$, the generator of $U$ is the free sheaf of $\mathbb Z/n$-modules on $U$ (`coefficientGenerator U n`). Assume $X$ Noetherian. Let $C$ be a complex, $b$ an integer, and assume the cohomology sheaf $H^b(C)$ is constructible torsion (as an abelian sheaf).
--
--   - `topGenerators`, `topGenerators_epi`: a chosen finite set of pairs (étale $X$-scheme $V$, section of $H^b(C)$ over $V$) such that the induced map from the direct sum of the corresponding generator sheaves to $H^b(C)$ is an epimorphism.
--   - `topRefinement`: for each such pair, chosen local lifts of the section to cycles over a finite affine étale cover of $V$ (a `CycleLiftData`).
--   - `topIndex`, `topChart`: the finite set of all charts of these covers and the chart of an index (abbreviations); `topIndex_finite`, `topChart_affine`: the set is finite and the charts affine (instances).
--   - `topCycleMap`: for each chart, the map from its generator to the cycle sheaf $Z^b(C)$ attached to the lifted cycle; `topCycleMap_homology_section`: its composite to $H^b(C)$ sends the tautological section to the restriction of the given section.
--   - `topSource`: the direct sum of the generators of all charts.
--   - `topToCycles`, `topToHomology`: the induced maps `topSource` $\to Z^b(C)$ and `topSource` $\to H^b(C)$; `topToHomology_epi`: the second is an epimorphism.
--   - `topSingleMap`: the morphism of complexes from `topSource` in degree $b$ to $C$; `topSingleMap_homology_epi`: it induces an epimorphism on $H^b$. All declarations are in the namespace `ResolutionChart`.
--
--   **Formalization Note.** Schemes are in universe $0$. The generators and refinements are obtained by choice. A local instance provides finite biproducts. The file also declares the local instance `topGeneratorsFiniteBiproducts`, not named above.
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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_7f.hex_99.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartCoefficients
import Definitions.hex_ec.hex_7b.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartLocalLifts
import Definitions.hex_a5.hex_7f.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartSingle
import Definitions.hex_bb.hex_52.Def_WeilConjectures_CurveTrace_PerfectResolutionChartBasic
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_9c.hex_d2.Thm_WeilConjectures_Etale_EmbedGlobal_exists_epi_genTot_small
set_option autoImplicit false

attribute [local instance] WeilConjectures.Etale.TorsionColim.hasFiniteBiproducts_sheaf'

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients HomologicalComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ} [IsNoetherian X]
  (C : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (b : ℤ)
  (hH : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)))

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.topGeneratorsFiniteBiproducts : HasFiniteBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) := Abelian.hasFiniteBiproducts


def _root_.WeilConjectures.CurveTrace.ResolutionChart.topGenerators : Finset (WeilConjectures.Etale.TorsionColim.Gen ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b))) :=
  (WeilConjectures.Etale.EmbedGlobal.exists_epi_genTot_small hH).choose

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topGenerators_epi : Epi (WeilConjectures.Etale.TorsionColim.genTot (WeilConjectures.CurveTrace.ResolutionChart.topGenerators C b hH)) :=
  (WeilConjectures.Etale.EmbedGlobal.exists_epi_genTot_small hH).choose_spec.2


def _root_.WeilConjectures.CurveTrace.ResolutionChart.topRefinement (a : WeilConjectures.CurveTrace.ResolutionChart.topGenerators C b hH) :
    WeilConjectures.CurveTrace.ResolutionChart.CycleLiftData C b a.val.V a.val.s := by
  letI := a.val.affine
  exact WeilConjectures.CurveTrace.ResolutionChart.localCycleLifts C b a.val.V a.val.s


abbrev _root_.WeilConjectures.CurveTrace.ResolutionChart.topIndex := Σ a : WeilConjectures.CurveTrace.ResolutionChart.topGenerators C b hH, (WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH a).index

instance _root_.WeilConjectures.CurveTrace.ResolutionChart.topIndex_finite : Finite (WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH) := by
  letI (a : WeilConjectures.CurveTrace.ResolutionChart.topGenerators C b hH) : Finite (WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH a).index :=
    (WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH a).finite_index
  infer_instance

abbrev _root_.WeilConjectures.CurveTrace.ResolutionChart.topChart (i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH) : X.Etale := (WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH i.1).chart i.2

instance _root_.WeilConjectures.CurveTrace.ResolutionChart.topChart_affine (i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH) : IsAffine (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i).left :=
  (WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH i.1).affine i.2


def _root_.WeilConjectures.CurveTrace.ResolutionChart.topCycleMap (i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH) : WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i) n ⟶ C.cycles b :=
  WeilConjectures.CurveTrace.ResolutionChart.coefficientOfSection _ n (C.cycles b) ((WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH i.1).cycle i.2)

theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topCycleMap_homology_section (i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH) :
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH i ≫ C.homologyπ b)).hom.app
      (op (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i)) (WeilConjectures.CurveTrace.ResolutionChart.canonicalSection (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i) n) =
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)).obj.map
          ((WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH i.1).arrow i.2).op i.1.val.s := by
  rw [Functor.map_comp]
  change (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b).hom.app _
    (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH i)).hom.app _ _) = _
  change (WeilConjectures.CurveTrace.ResolutionChart.cycleProjection C b).hom.app _
    (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (WeilConjectures.CurveTrace.ResolutionChart.coefficientOfSection _ n (C.cycles b) _)).hom.app _ _) = _
  rw [WeilConjectures.CurveTrace.ResolutionChart.coefficientOfSection_apply]
  exact (WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH i.1).equation i.2


def _root_.WeilConjectures.CurveTrace.ResolutionChart.topSource : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n := ⨁ fun i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH => WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i) n

def _root_.WeilConjectures.CurveTrace.ResolutionChart.topToCycles : WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH ⟶ C.cycles b := biproduct.desc (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH)

def _root_.WeilConjectures.CurveTrace.ResolutionChart.topToHomology : WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH ⟶ C.homology b := WeilConjectures.CurveTrace.ResolutionChart.topToCycles C b hH ≫ C.homologyπ b


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topToHomology_epi : Epi (WeilConjectures.CurveTrace.ResolutionChart.topToHomology C b hH) := by
  classical
  refine ⟨?_⟩
  intro Z u v huv
  apply (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map_injective
  letI := WeilConjectures.CurveTrace.ResolutionChart.topGenerators_epi C b hH
  apply (cancel_epi (WeilConjectures.Etale.TorsionColim.genTot (WeilConjectures.CurveTrace.ResolutionChart.topGenerators C b hH))).1
  refine biproduct.hom_ext' _ _ (fun a => ?_)
  simp only [WeilConjectures.Etale.TorsionColim.ι_genTot_assoc]
  apply WeilConjectures.Etale.TorsionColim.hom_ext_eSec
  change ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map u).hom.app (op a.val.V)
      ((WeilConjectures.Etale.TorsionColim.gen a.val.s a.val.hs).hom.app _ (WeilConjectures.Etale.TorsionColim.eSec a.val.V a.val.N)) =
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map v).hom.app (op a.val.V)
      ((WeilConjectures.Etale.TorsionColim.gen a.val.s a.val.hs).hom.app _ (WeilConjectures.Etale.TorsionColim.eSec a.val.V a.val.N))
  rw [WeilConjectures.Etale.TorsionColim.gen_app_eSec]
  apply sub_eq_zero.mp
  let D := WeilConjectures.CurveTrace.ResolutionChart.topRefinement C b hH a
  have hcov : Sieve.ofArrows D.chart D.arrow ∈ FiniteFields.Etale.smallEtaleSiteTopology X a.val.V := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff D.arrow).mpr
    exact Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (D.covers x))
  apply WeilConjectures.Etale.ProLim.sheaf_eq_zero_of_ofArrows ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj Z) D.arrow hcov
  intro j
  let i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH := ⟨a, j⟩
  have hi : (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH i ≫ C.homologyπ b) ≫ u =
      (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH i ≫ C.homologyπ b) ≫ v := by
    have h := congrArg (fun k => biproduct.ι
      (fun i : WeilConjectures.CurveTrace.ResolutionChart.topIndex C b hH => WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i) n) i ≫ k) huv
    simpa only [WeilConjectures.CurveTrace.ResolutionChart.topToHomology, WeilConjectures.CurveTrace.ResolutionChart.topToCycles, Category.assoc, biproduct.ι_desc_assoc] using h
  have he := congrArg (fun k : WeilConjectures.CurveTrace.ResolutionChart.coefficientGenerator (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i) n ⟶ Z =>
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map k).hom.app (op (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i))
      (WeilConjectures.CurveTrace.ResolutionChart.canonicalSection (WeilConjectures.CurveTrace.ResolutionChart.topChart C b hH i) n)) hi
  simp only [Functor.map_comp] at he
  change ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map u).hom.app _
      (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH i ≫ C.homologyπ b)).hom.app _ _) =
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map v).hom.app _
      (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map (WeilConjectures.CurveTrace.ResolutionChart.topCycleMap C b hH i ≫ C.homologyπ b)).hom.app _ _) at he
  rw [WeilConjectures.CurveTrace.ResolutionChart.topCycleMap_homology_section] at he
  rw [map_sub, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact sub_eq_zero.mpr he


def _root_.WeilConjectures.CurveTrace.ResolutionChart.topSingleMap : (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) b).obj (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH) ⟶ C :=
  WeilConjectures.CurveTrace.ResolutionChart.singleFromCycles C b (WeilConjectures.CurveTrace.ResolutionChart.topToCycles C b hH)


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topSingleMap_homology_epi : Epi (homologyMap (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) b) := by
  haveI := WeilConjectures.CurveTrace.ResolutionChart.topToHomology_epi C b hH
  change Epi (homologyMap (WeilConjectures.CurveTrace.ResolutionChart.singleFromCycles C b (WeilConjectures.CurveTrace.ResolutionChart.topToCycles C b hH)) b)
  rw [WeilConjectures.CurveTrace.ResolutionChart.singleFromCycles_homology]
  change Epi ((singleObjHomologySelfIso (ComplexShape.up ℤ) b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH)).hom ≫
    WeilConjectures.CurveTrace.ResolutionChart.topToHomology C b hH)
  infer_instance

end WeilConjectures.CurveTrace.ResolutionChart

end


