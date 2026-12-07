-- Prove2me | Definitions.hex_a8.hex_df.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorGeometricCone
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorGeometricCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:50.552482+00:00
-- url     : https://prove2.me/theorems/a8df628b-723b-506e-86e0-68b1ca3ca6ec
-- title:
--   $X$ Noetherian: if a complex of $\mathbb Z/n$-sheaves has constructible $H^b$ and stalks of Tor-amplitude in $[a,b]$, $a<b$, the cone of its top-generator map has stalks of Tor-amplitude in $[a,b-1]$
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. Sheaves of $\mathbb Z/n$-modules are taken on the small étale site of $X$ and form the category `Coefficients.Sheaves X n`; `Coefficients.forgetFunctor` sends such a sheaf to its underlying abelian sheaf. A sheaf is constructible torsion if its underlying abelian sheaf satisfies `IsConstructibleTorsion`. A complex $K$ of sheaves of $\mathbb Z/n$-modules with cohomology zero above an integer `bound` satisfies `StalkHasTorAmplitude n K bound a b` if, for every separably closed field $\Omega$ and every geometric point $s\colon\operatorname{Spec}\Omega\to X$, the class of the complex of stalks $K_s$ has Tor-amplitude in $[a,b]$ in the sense of `ModuleHasTorAmplitude`.
--
--   Suppose $X$ Noetherian. For a complex $K$ and an integer $b$ with $H^b(K)$ constructible torsion, `topSource K b hH` is a sheaf and `topSingleMap K b hH` a morphism from it, placed in degree $b$, to $K$, both defined in another bundle.
--
--   - `ProjectiveCoeff.Tor.stalk_homologyMap_epi`: for a point $\Phi$ of the small étale site and a morphism of complexes $u\colon K\to L$ such that $H^b(u)$ is an epimorphism, the map induced on $H^b$ by the fibre of $u$ at $\Phi$ is an epimorphism.
--   - `ProjectiveCoeff.Tor.topSource_native_stalk_projective`: if $H^b(K)$ is constructible torsion, then for every separably closed field $\Omega$ and every geometric point $s\colon\operatorname{Spec}\Omega\to X$ the stalk of `topSource K b hH` at $s$ is a projective $\mathbb Z/n$-module.
--   - `ProjectiveCoeff.Tor.topCone_hasTorAmplitude`: let $K$ have cohomology zero above `bound`, $H^b(K)$ constructible torsion, $a<b$ and `StalkHasTorAmplitude n K bound a b`. Then the mapping cone of `topSingleMap K b hH` satisfies `StalkHasTorAmplitude` with bound $b$ and interval $[a,b-1]$.
--   - `ProjectiveCoeff.Tor.geometricConeNativeStalkAdditive`: a local instance, additivity of the fibre functor of a point with values in $\mathbb Z/n$-modules.
--
--   **Formalization Note.** $X$ is in universe $0$, $\Omega$ in `Type`. The hypothesis on $X$ is the Mathlib class `IsNoetherian`. The boundedness instance of the cone needed to state the conclusion is supplied by `cone_isLE_of_single`.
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
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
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
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_49.hex_33.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorAmplitudeCone
import Definitions.hex_3b.hex_40.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorConcentration
import Definitions.hex_92.hex_b3.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorLocalized
import Definitions.hex_6b.hex_71.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopGenerators
import Definitions.hex_14.hex_ca.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopStalks
import Definitions.hex_8e.hex_eb.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorIntrinsic
import Definitions.hex_60.hex_72.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorLocalized
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.perfectParallelProjectiveCoeffTorIntrinsicAdditive
attribute [local instance] WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.perfectParallelProjectiveCoeffTorStalksAdditive
attribute [local instance] WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkAbAdditive

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CoefficientComplex.Coefficients

variable {X : Scheme.{0}} {n : ℕ} [IsNoetherian X]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

local instance _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.geometricConeNativeStalkAdditive
    (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology X)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalk_homologyMap_epi
    (Φ : GrothendieckTopology.Point.{0} (FiniteFields.Etale.smallEtaleSiteTopology X))
    {K L : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ} (u : K ⟶ L) (b : ℤ)
    [Epi (homologyMap u b)] :
    Epi (homologyMap (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).map u) b) := by
  have he :
      homologyMap (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).map u) b ≫
          (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHomologyIso n Φ L b).hom =
        (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHomologyIso n Φ K b).hom ≫
          (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).map (homologyMap u b) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (.up ℤ) b).map u)
      (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n)))
  haveI : Epi (homologyMap (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).map u) b ≫
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHomologyIso n Φ L b).hom) := by
    rw [he]
    infer_instance
  exact (epi_comp_iff_of_isIso _ (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHomologyIso n Φ L b).hom).1 inferInstance


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topSource_native_stalk_projective
    (K : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (b : ℤ)
    (hH : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (K.homology b)))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Projective (((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{1} (ZMod n))).obj
      (WeilConjectures.CurveTrace.ResolutionChart.topSource K b hH)) := by
  let Φ := Scheme.pointSmallEtale s
  let F := WeilConjectures.CurveTrace.ResolutionChart.topSource K b hH
  let B := (Φ.sheafFiber (A := Ab.{1})).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj F)
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n B
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (Φ.sheafFiber (A := Ab.{1})) n _ (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forget_killed X n F))
  letI : Module.Projective (ZMod n) B :=
    WeilConjectures.CurveTrace.ResolutionChart.topSource_stalk_projective K b hH s
  letI : Module.Projective (ZMod n) ((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).obj F) :=
    Module.Projective.of_equiv (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkCoefficientEquiv n Φ F).symm
  infer_instance


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topCone_hasTorAmplitude
    (K : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (bound a b : ℤ) [K.IsLE bound]
    (hH : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (K.homology b)))
    (hab : a < b) (hK : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.StalkHasTorAmplitude n K bound a b) :
    letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_isLE n K bound a b hK
    letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_isLE_of_single (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap K b hH) b
      (fun q hq => isZero_single_obj_X (.up ℤ) b (WeilConjectures.CurveTrace.ResolutionChart.topSource K b hH) q hq)
    WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.StalkHasTorAmplitude n (CochainComplex.mappingCone (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap K b hH))
      b a (b - 1) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkHasTorAmplitude_isLE n K bound a b hK
  let F := WeilConjectures.CurveTrace.ResolutionChart.topSource K b hH
  let S := (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (.up ℤ) b).obj F
  let u := WeilConjectures.CurveTrace.ResolutionChart.topSingleMap K b hH
  have hs : ∀ q : ℤ, q ≠ b → IsZero (S.X q) :=
    fun q hq => isZero_single_obj_X (.up ℤ) b F q hq
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_isLE_of_single u b hs
  intro Ω _ _ s
  let Φ := Scheme.pointSmallEtale s
  let G := Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))
  let S' := (G.mapHomologicalComplex (.up ℤ)).obj S
  let K' := (G.mapHomologicalComplex (.up ℤ)).obj K
  let u' := (G.mapHomologicalComplex (.up ℤ)).map u
  letI : Projective (G.obj F) := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topSource_native_stalk_projective K b hH s
  have hs' : ∀ q : ℤ, q ≠ b → IsZero (S'.X q) := fun q hq => G.map_isZero (hs q hq)
  haveI : ∀ q : ℤ, Projective (S'.X q) := by
    intro q
    by_cases hq : q = b
    · subst q
      exact Projective.of_iso (G.mapIso (singleObjXSelf (.up ℤ) b F)).symm inferInstance
    · exact (hs' q hq).projective
  haveI : Epi (homologyMap u b) := WeilConjectures.CurveTrace.ResolutionChart.topSingleMap_homology_epi K b hH
  haveI : Epi (homologyMap u' b) := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalk_homologyMap_epi Φ u b
  have ht : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.ModuleHasTorAmplitude (DerivedCategory.Q.obj K') b a b :=
    (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_change_bound _ bound b a b).1 (hK Ω s)
  have hm := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleCone_hasTorAmplitude u' a b hab hs' ht
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_isLE_of_single u' b hs'
  exact (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_iso
    (DerivedCategory.Q.mapIso (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.stalkConeIso n Φ u)) b b a (b - 1)).2 hm

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

end


