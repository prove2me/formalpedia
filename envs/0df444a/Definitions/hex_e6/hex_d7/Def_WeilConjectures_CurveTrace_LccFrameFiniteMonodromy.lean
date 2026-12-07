-- Prove2me | Definitions.hex_e6.hex_d7.Def_WeilConjectures_CurveTrace_LccFrameFiniteMonodromy
-- name    : WeilConjectures_CurveTrace_LccFrameFiniteMonodromy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:48:19.809969+00:00
-- url     : https://prove2.me/theorems/e6d7a557-3997-5b9c-b243-10ae1c949d5f
-- title:
--   For a finite frame cover of a sheaf killed by $n\neq0$ on a nonempty scheme, the coefficient group with its automorphism action is isomorphic to the canonical coefficient module over the group algebra
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ a finite abelian group and $R$ a finite frame cover of $L$ with values in $M$, with total space $P$. Let $G$ be the group `FrameCover.Group M` of additive automorphisms of $M$. Suppose $X$ nonempty, $n\ne0$ and $n\cdot\mathrm{id}_L=0$, so that $M$ is a $\mathbb Z/n$-module with an action of $G$; let $\Lambda=(\mathbb Z/n)[G]$. Let $D$ be the dual coefficient module of $R$ (`dualCoefficient`), `canonicalCoefficient` the $\Lambda$-module $\operatorname{Hom}_\Lambda(D,\Lambda)$, and `monodromyCoefficient` the $\Lambda$-module $M$.
--
--   - `FiniteFrameCover.finiteCanonicalCoefficientEquiv`: a $\mathbb Z/n$-linear isomorphism from $M$ to `canonicalCoefficient`, composed of the evaluation isomorphism of $M$ with its double dual, the dual of `dualCoefficientEquiv`, and the inverse of `TensorHom.dualFrobeniusEquiv`.
--   - `FiniteFrameCover.finiteCanonicalCoefficientEquiv_value`: for $m\in M$ and $q\in D$, the image of $m$, read through `dualFrobeniusEquiv`, takes at $q$ the value of the functional of $q$ at $m$.
--   - `FiniteFrameCover.finiteCanonicalCoefficientEquiv_action`: for $g\in G$, the image of $g(m)$ is $g$ times the image of $m$.
--   - `FiniteFrameCover.finiteMonodromyCoefficientIso`: the resulting isomorphism of $\Lambda$-modules between `monodromyCoefficient` and `canonicalCoefficient`.
--
--   **Formalization Note.** Schemes and $M$ are in universe $0$. The reflexivity of $M$ over $\mathbb Z/n$ used for the evaluation isomorphism is the statement `FiniteCoefficients.finite_reflexive` of another bundle.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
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
import Mathlib.Algebra.Group.Equiv.Opposite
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
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_1b.hex_11.Def_WeilConjectures_CurveTrace_LccFrameBidual
import Definitions.hex_a8.hex_8d.Def_WeilConjectures_CurveTrace_LccFrameCanonicalCoefficient
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_b8.hex_30.Def_WeilConjectures_CurveTrace_LccFrameDualFunctionals
import Definitions.hex_8d.hex_b5.Def_WeilConjectures_CurveTrace_LccFrameMonodromyCoefficient
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_a8.hex_d6.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficientReflexivity
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_b7.hex_ce.Def_WeilConjectures_CurveTrace_PerfectFrobeniusDual
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.FiniteFrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [Nonempty X] {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : n • 𝟙 L = 0)

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv :
    letI := R.coefficientModule hn
    M ≃ₗ[ZMod n] WeilConjectures.CurveTrace.FiniteFrameCover.canonicalCoefficient R n hn := by
  letI := R.coefficientModule hn
  letI : Module.IsReflexive (ZMod n) M := WeilConjectures.CurveTrace.FiniteCoefficients.finite_reflexive n M
  letI : Module (ZMod n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn) :=
    WeilConjectures.CurveTrace.TensorHom.coeffModule (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)
  exact ((Module.evalEquiv (ZMod n) M).trans (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficientEquiv R n hn).dualMap).trans
    (WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)).symm

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv_value (m : M) (q : WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn) :
    WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)
      (WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv R n hn m) q = (WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional R n hn q m).down := by
  letI := R.coefficientModule hn
  change WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv _ _ _
    ((WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv _ _ _).symm _) q = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv_action (g : WeilConjectures.CurveTrace.FrameCover.Group M) (m : M) :
    WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv R n hn (g.toAdd m) =
      (MonoidAlgebra.single g 1 : WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) •
        finiteCanonicalCoefficientEquiv R n hn m := by
  apply (WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)).injective
  apply DFunLike.coe_injective
  funext q
  rw [WeilConjectures.CurveTrace.TensorHom.dualFrobeniusEquiv_group_action, WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv_value,
    WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv_value]
  have h := congrArg (fun ℓ : M →+ ULift.{1} (ZMod n) => (ℓ m).down)
    (WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional_action R n hn g⁻¹ q)
  exact h.symm

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.finiteMonodromyCoefficientIso : WeilConjectures.CurveTrace.FiniteFrameCover.monodromyCoefficient R n hn ≅ WeilConjectures.CurveTrace.FiniteFrameCover.canonicalCoefficient R n hn := by
  letI := R.coefficientModule hn
  let N := WeilConjectures.CurveTrace.FiniteFrameCover.canonicalCoefficient R n hn
  let e : M ≃+ RestrictScalars (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N :=
    (WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv R n hn).toAddEquiv.trans
      (RestrictScalars.addEquiv (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N).symm
  let e' : M ≃ₗ[ZMod n] RestrictScalars (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N :=
    { e with map_smul' r m := ZMod.map_smul e.toAddMonoidHom r m }
  let h : (R.representation hn).Equiv (Representation.ofModule N) :=
    Representation.Equiv.mk e' (by
      intro g
      apply LinearMap.ext
      intro m
      change WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv R n hn (g.toAdd m) =
        (MonoidAlgebra.single g 1 : WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) •
          WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv R n hn m
      exact WeilConjectures.CurveTrace.FiniteFrameCover.finiteCanonicalCoefficientEquiv_action R n hn g m)
  exact (Rep.toModuleMonoidAlgebra.mapIso (Rep.mkIso h)) ≪≫ Rep.counitIso N

end WeilConjectures.CurveTrace.FiniteFrameCover

end


