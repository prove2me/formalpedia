-- Prove2me | Definitions.hex_c7.hex_c5.Def_WeilConjectures_CurveTrace_LccFrameHomFibreCoordinates
-- name    : WeilConjectures_CurveTrace_LccFrameHomFibreCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:40.327501+00:00
-- url     : https://prove2.me/theorems/c7c57852-be66-550f-a650-c5a97c44de1a
-- title:
--   The stalk of the sheaf of equivariant homomorphisms into the regular sheaf of a finite frame cover, as $\mathbb Z/n$-linear functionals
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to X$. Let $G=\operatorname{Aut}(M)$, $n\ne0$ an integer, $\Lambda=(\mathbb Z/n)[G]$, and $Q$ a finite $\Lambda$-module. Let $s\colon\operatorname{Spec}\Omega\to X$ be a geometric point ($\Omega$ algebraically closed) and $t$ a point of $P$ over $s$. Write $\mathcal R$ for the regular sheaf of the cover with coefficients $\mathbb Z/n$, with its $G$-action, and $\mathcal R_s$ for its stalk at $s$, a $\Lambda$-module.
--
--   - `largeLinearEquiv`, `linearEquiv`: a bijection $\operatorname{Hom}_\Lambda(Q,\mathcal R_s)\simeq\operatorname{Hom}_{\mathbb Z/n}(Q,\mathbb Z/n)$, obtained from the identification of $\mathcal R_s$ with a coinduced module given by $t$ and from the adjunction between restriction and coextension of scalars along $\mathbb Z/n\to\Lambda$. The first is the version for the universe lift of $Q$.
--   - `liftDomain`: for modules $B$, $C$ over a semiring, the bijection between linear maps $B\to C$ and linear maps from the universe lift of $B$ to $C$.
--   - `linearEquiv_apply`: $\mathrm{linearEquiv}(f)(q)$ is the value at $1\in G$ of the coordinates of $f(q)\in\mathcal R_s$.
--   - `coefficients`: the sheaf of additive $G$-equivariant maps from $Q$ to $\mathcal R$ (an abbreviation).
--   - `equiv`: a bijection between the stalk at $s$ of `coefficients` and $\operatorname{Hom}_{\mathbb Z/n}(Q,\mathbb Z/n)$.
--   - `toLinear`: the $\Lambda$-linear map $Q\to\mathcal R_s$ attached to an element of that stalk.
--   - `equiv_apply`: $\mathrm{equiv}(z)(q)$ is the value at $1\in G$ of the coordinates of the image of $z$ under the stalk of the evaluation-at-$q$ map `coefficients` $\to\mathcal R$.
--
--   **Formalization Note.** Schemes and $M$, $Q$, $\Omega$ are in universe $0$; stalks are abelian groups in universe $1$, so $\mathbb Z/n$ appears as `ULift (ZMod n)`. The bijections are stated as bijections of sets (`≃`), not as linear isomorphisms. Two local instances (the $\mathbb Z/n$-module structure on $Q$ and additivity of the stalk functor) are used inside the file. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[NeZero n]` is not a hypothesis of `largeLinearEquiv`, `linearEquiv`, `coefficients`, `equiv`, `toLinear`; `[Finite Q]` is not a hypothesis of `largeLinearEquiv`, `linearEquiv`. The file also declares the local instances `lccFrameHomFibreCoordinatesModule`, `lccFrameHomFibreCoordinatesAdditive`, not named above.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_0e.hex_94.Def_WeilConjectures_CurveTrace_PerfectCoinducedValues
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_91.hex_f4.Def_WeilConjectures_CurveTrace_PerfectFiniteHomElements
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_5a.hex_14.Def_WeilConjectures_CurveTrace_PerfectFiniteHomTorsion
import Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres
import Definitions.hex_a5.hex_b8.Def_WeilConjectures_CurveTrace_PerfectFrameFibreCoordinatesHeavy
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_00.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModulesHeavy
import Definitions.hex_b1.hex_22.Def_WeilConjectures_CurveTrace_PerfectGaloisCompactComplex
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FrameHomFibre

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X)
  (n : ℕ) [NeZero n] (t : WeilConjectures.Etale.FibPt R.P.hom s)
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) [Finite Q]

local instance _root_.WeilConjectures.CurveTrace.FrameHomFibre.lccFrameHomFibreCoordinatesModule : Module (ZMod n) Q :=
  Module.compHom Q (algebraMap (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n))

local instance _root_.WeilConjectures.CurveTrace.FrameHomFibre.lccFrameHomFibreCoordinatesAdditive : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

def _root_.WeilConjectures.CurveTrace.FrameHomFibre.largeLinearEquiv :
    (ULift.{1} Q →ₗ[WeilConjectures.CurveTrace.FrameFibreModule.algebra R n] WeilConjectures.CurveTrace.FrameFibreModule.moduleObject R s n) ≃
      (ULift.{1} Q →ₗ[ZMod n] ULift.{1} (ZMod n)) :=
  (ModuleCat.homAddEquiv (M := ModuleCat.of (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) (ULift.{1} Q))
    (N := WeilConjectures.CurveTrace.FrameFibreModule.moduleObject R s n)).symm.toEquiv |>.trans
      ((Iso.homCongr (Iso.refl _) (WeilConjectures.CurveTrace.FrameFibreModule.coinductionIso R s n t)).trans
        (((ModuleCat.restrictCoextendScalarsAdj
          (algebraMap (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n))).homEquiv
            (ModuleCat.of (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) (ULift.{1} Q)) (WeilConjectures.CurveTrace.FrameFibreModule.baseModule n)).symm.trans
          (ModuleCat.homAddEquiv).toEquiv))

def _root_.WeilConjectures.CurveTrace.FrameHomFibre.liftDomain (S : Type*) [Semiring S] (B : Type*) [AddCommMonoid B] [Module S B]
    (C : Type*) [AddCommMonoid C] [Module S C] :
    (B →ₗ[S] C) ≃ (ULift.{1} B →ₗ[S] C) where
  toFun f := f.comp ULift.moduleEquiv.toLinearMap
  invFun f := f.comp ULift.moduleEquiv.symm.toLinearMap
  left_inv f := by ext b; rfl
  right_inv f := by ext b; rfl

def _root_.WeilConjectures.CurveTrace.FrameHomFibre.linearEquiv :
    (Q →ₗ[WeilConjectures.CurveTrace.FrameFibreModule.algebra R n] WeilConjectures.CurveTrace.FrameFibreModule.moduleObject R s n) ≃
      (Q →ₗ[ZMod n] ULift.{1} (ZMod n)) :=
  (WeilConjectures.CurveTrace.FrameHomFibre.liftDomain (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) Q (WeilConjectures.CurveTrace.FrameFibreModule.moduleObject R s n)).trans
    ((WeilConjectures.CurveTrace.FrameHomFibre.largeLinearEquiv R s n t Q).trans (WeilConjectures.CurveTrace.FrameHomFibre.liftDomain (ZMod n) Q (ULift.{1} (ZMod n))).symm)

theorem _root_.WeilConjectures.CurveTrace.FrameHomFibre.linearEquiv_apply
    (f : Q →ₗ[WeilConjectures.CurveTrace.FrameFibreModule.algebra R n] WeilConjectures.CurveTrace.FrameFibreModule.moduleObject R s n) (q : Q) :
    WeilConjectures.CurveTrace.FrameHomFibre.linearEquiv R s n t Q f q = WeilConjectures.CurveTrace.FrameFibreModule.coordinates R s n t (f q) 1 := by
  change WeilConjectures.CurveTrace.CoinducedValues.values n (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FrameFibreModule.baseModule n)
    (WeilConjectures.CurveTrace.FrameFibreModule.coinductionMap R s n t (f q)) 1 = _
  exact WeilConjectures.CurveTrace.FrameFibreModule.coinductionMap_values R s n t (f q) 1

abbrev _root_.WeilConjectures.CurveTrace.FrameHomFibre.coefficients : FiniteFields.Etale.SmallEtaleAbelianSheaf X :=
  (WeilConjectures.CurveTrace.FiniteHom.functor (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)).obj
    (⟨WeilConjectures.CurveTrace.FrameCanonical.coefficients R n, WeilConjectures.CurveTrace.FrameCanonical.action R n⟩ :
      Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) (WeilConjectures.CurveTrace.FrameCover.Group M))

def _root_.WeilConjectures.CurveTrace.FrameHomFibre.equiv : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.FrameHomFibre.coefficients R n Q) ≃
    (Q →ₗ[ZMod n] ULift.{1} (ZMod n)) :=
  (WeilConjectures.CurveTrace.FiniteHom.comparisonIso (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
    (Scheme.pointSmallEtale s).sheafFiber
    (⟨WeilConjectures.CurveTrace.FrameCanonical.coefficients R n, WeilConjectures.CurveTrace.FrameCanonical.action R n⟩ :
      Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) (WeilConjectures.CurveTrace.FrameCover.Group M))).addCommGroupIsoToAddEquiv.toEquiv |>.trans
      ((WeilConjectures.CurveTrace.FiniteHom.torsionHomEquiv n (WeilConjectures.CurveTrace.FrameCover.Group M)
        ((Scheme.pointSmallEtale s).sheafFiber.obj (WeilConjectures.CurveTrace.FrameCanonical.coefficients R n))
        (WeilConjectures.CurveTrace.TorsionActions.throughKilled (Scheme.pointSmallEtale s).sheafFiber n
          (WeilConjectures.CurveTrace.FrameCanonical.coefficients R n) (WeilConjectures.CurveTrace.GaloisPush.nsmul_regularZMod R.P n))
        (WeilConjectures.CurveTrace.TorsionActions.throughAction (Scheme.pointSmallEtale s).sheafFiber _ (WeilConjectures.CurveTrace.FrameCanonical.action R n))
        Q).toEquiv.trans (WeilConjectures.CurveTrace.FrameHomFibre.linearEquiv R s n t Q))

def _root_.WeilConjectures.CurveTrace.FrameHomFibre.toLinear (z : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj
    (WeilConjectures.CurveTrace.FrameHomFibre.coefficients R n Q)) : Q →ₗ[WeilConjectures.CurveTrace.FrameFibreModule.algebra R n] WeilConjectures.CurveTrace.FrameFibreModule.moduleObject R s n :=
  WeilConjectures.CurveTrace.FiniteHom.torsionHomEquiv n (WeilConjectures.CurveTrace.FrameCover.Group M)
    ((Scheme.pointSmallEtale s).sheafFiber.obj (WeilConjectures.CurveTrace.FrameCanonical.coefficients R n))
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (Scheme.pointSmallEtale s).sheafFiber n
      (WeilConjectures.CurveTrace.FrameCanonical.coefficients R n) (WeilConjectures.CurveTrace.GaloisPush.nsmul_regularZMod R.P n))
    (WeilConjectures.CurveTrace.TorsionActions.throughAction (Scheme.pointSmallEtale s).sheafFiber _ (WeilConjectures.CurveTrace.FrameCanonical.action R n)) Q
    ((WeilConjectures.CurveTrace.FiniteHom.comparisonIso (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
      (Scheme.pointSmallEtale s).sheafFiber
      (⟨WeilConjectures.CurveTrace.FrameCanonical.coefficients R n, WeilConjectures.CurveTrace.FrameCanonical.action R n⟩ :
        Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) (WeilConjectures.CurveTrace.FrameCover.Group M))).hom z)

theorem _root_.WeilConjectures.CurveTrace.FrameHomFibre.equiv_apply (z : ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})).obj (WeilConjectures.CurveTrace.FrameHomFibre.coefficients R n Q)) (q : Q) :
    WeilConjectures.CurveTrace.FrameHomFibre.equiv R s n t Q z q = WeilConjectures.CurveTrace.FrameFibre.coordinates R s t (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)
      ((Scheme.pointSmallEtale s).sheafFiber.map
        (kernel.ι (WeilConjectures.CurveTrace.FiniteHom.relationMap (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
          (⟨WeilConjectures.CurveTrace.FrameCanonical.coefficients R n, WeilConjectures.CurveTrace.FrameCanonical.action R n⟩ :
            Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) (WeilConjectures.CurveTrace.FrameCover.Group M))) ≫
          Pi.π (fun _ : Q => WeilConjectures.CurveTrace.FrameCanonical.coefficients R n) q) z) 1 := by
  change WeilConjectures.CurveTrace.FrameHomFibre.linearEquiv R s n t Q (WeilConjectures.CurveTrace.FrameHomFibre.toLinear R s n Q z) q = _
  rw [WeilConjectures.CurveTrace.FrameHomFibre.linearEquiv_apply R s n t Q]
  unfold WeilConjectures.CurveTrace.FrameHomFibre.toLinear
  change WeilConjectures.CurveTrace.FrameFibre.coordinates R s t (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)
    (show _ from WeilConjectures.CurveTrace.FiniteHom.torsionHomEquiv _ _ _ _ _ _ _ q) 1 = _
  rw [WeilConjectures.CurveTrace.FiniteHom.torsionHomEquiv_apply]
  exact congrArg (fun a => WeilConjectures.CurveTrace.FrameFibre.coordinates R s t (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n) a 1)
    (congrArg (fun k => k.hom z) (WeilConjectures.CurveTrace.FiniteHom.comparisonIso_π
    (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q) (Scheme.pointSmallEtale s).sheafFiber
    (⟨WeilConjectures.CurveTrace.FrameCanonical.coefficients R n, WeilConjectures.CurveTrace.FrameCanonical.action R n⟩ :
      Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) (WeilConjectures.CurveTrace.FrameCover.Group M)) q))

end WeilConjectures.CurveTrace.FrameHomFibre

end


