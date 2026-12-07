-- Prove2me | Definitions.hex_5b.hex_32.Def_WeilConjectures_CurveTrace_PerfectDescendedTensor
-- name    : WeilConjectures_CurveTrace_PerfectDescendedTensor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:59:50.302661+00:00
-- url     : https://prove2.me/theorems/5b32d3da-0124-5297-9560-b98a7a5f11e6
-- title:
--   Tensor products of the perfect complex of a frame cover of an open of a smooth proper curve over a finite field with coefficient modules, their comparison with complexes of homomorphisms, Frobenius
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, with total space $P\to U$, and $n$ a natural number. Suppose moreover that $c$ is proper, smooth of relative dimension $1$ and geometrically integral, and that $n\ne0$ is nonzero in $k$. Let $G$ be the group of additive automorphisms of $M$, $\Lambda=(\mathbb Z/n)[G]$, and $P^\bullet$ the complex of $\Lambda$-modules `FrameShriek.descendedPerfectComplex c U R n hn`, a chosen complex modelling the descended regular complex.
--
--   - `FrameShriek.descendedRightModel`: $P^\bullet$ as a complex of right $\Lambda$-modules through the antipode.
--   - `FrameShriek.descendedRight_finite`, `FrameShriek.descendedRight_projective`: every term of `descendedRightModel` is a finite set and a projective right $\Lambda$-module.
--   - `FrameShriek.descendedCoefficientTensor`: for a $\Lambda$-module $N$ with compatible $\mathbb Z/n$-module structure, the complex of $\mathbb Z/n$-modules obtained by tensoring `descendedRightModel` over $\Lambda$ with $N$ (`Balanced.tensorComplex`).
--   - `FrameShriek.descendedCoefficientTensor_finite_projective`: if $N$ is finite and projective over $\mathbb Z/n$, every term of `descendedCoefficientTensor` is a finite projective $\mathbb Z/n$-module.
--   - `FrameShriek.descendedTensorModel`: for a $\Lambda$-module $Q$, the complex of $\mathbb Z/n$-modules obtained by applying `TensorHom.tensorFunctor` for $Q$ termwise to $P^\bullet$, with terms $(P^i)^{\mathrm r}\otimes_\Lambda\operatorname{Hom}_\Lambda(Q,\Lambda)$.
--   - `FrameShriek.descendedTensorHomIso`: the isomorphism between the complex of abelian groups underlying `descendedTensorModel` and `descendedHomModel c U R n hn Q`, the complex $\operatorname{Hom}_\Lambda(Q,P^\bullet)$; it is `TensorHom.complexIso`.
--   - `FrameShriek.descendedTensorDerivedIso`: if $Q$ is finite, the isomorphism, in the derived category of abelian groups, between the derived global sections on $X_{\bar k}$ of the sheaf `descendedHomCoefficients c U R n Q` and the class of the complex underlying `descendedTensorModel`.
--   - `FrameShriek.descendedTensorFrobenius`: if $k$ has characteristic $p$, the endomorphism of `descendedTensorModel` induced termwise by `descendedPerfectFrobenius c U R n hn p`.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$, $M$, $N$ in `Type`; $Q$ is in universe $0$. The compiled definitions `descendedTensorModel`, `descendedTensorHomIso` and `descendedTensorFrobenius` do not carry the hypothesis that $Q$ is finite, which the file declares as a variable. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite Q]` is not a hypothesis of `descendedTensorModel`, `descendedTensorHomIso`, `descendedTensorFrobenius`.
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
import Mathlib.Algebra.CharP.Frobenius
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
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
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
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
import Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
import Definitions.hex_30.hex_6a.Def_WeilConjectures_CurveTrace_PerfectCanonicalDual
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_04.hex_73.Def_WeilConjectures_CurveTrace_PerfectDescendedHom
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_92.hex_48.Def_WeilConjectures_CurveTrace_PerfectTensorHomNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffTower

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

attribute [local instance] WeilConjectures.CurveTrace.TensorHom.coeffModule WeilConjectures.CurveTrace.TensorHom.coeffTower
  WeilConjectures.CurveTrace.Balanced.coeffModule WeilConjectures.CurveTrace.Balanced.coeffTower

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRightModel : CochainComplex (ModuleCat.{1} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)ᵐᵒᵖ) ℤ :=
  ((WeilConjectures.CurveTrace.GroupRingOpposite.rightFunctor (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRight_finite (i : ℤ) : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) := by
  let : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) := WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn i
  exact WeilConjectures.CurveTrace.GroupRingOpposite.finite_right (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) _

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedRight_projective (i : ℤ) :
    Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)ᵐᵒᵖ ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) := by
  let : Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) := WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn i
  exact WeilConjectures.CurveTrace.GroupRingOpposite.projective_right (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) _

section Coefficient

variable (N : Type) [AddCommGroup N] [Module (ZMod n) N]
  [Module (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N] [IsScalarTower (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N]

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  WeilConjectures.CurveTrace.Balanced.tensorComplex (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) N (WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn)

theorem _root_.WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor_finite_projective
    [Module.Finite (ZMod n) N] [Module.Projective (ZMod n) N] (i : ℤ) :
    Module.Finite (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N).X i) ∧
      Module.Projective (ZMod n) ((WeilConjectures.CurveTrace.FrameShriek.descendedCoefficientTensor c U R n hn N).X i) := by
  let (j : ℤ) : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X j) := WeilConjectures.CurveTrace.FrameShriek.descendedRight_finite c U R n hn j
  let (j : ℤ) : Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)ᵐᵒᵖ
      ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X j) := Module.Finite.of_finite
  let (j : ℤ) : Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)ᵐᵒᵖ
      ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X j) := WeilConjectures.CurveTrace.FrameShriek.descendedRight_projective c U R n hn j
  change Module.Finite (ZMod n)
      (WeilConjectures.CurveTrace.Balanced.Tensor (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) N) ∧
    Module.Projective (ZMod n)
      (WeilConjectures.CurveTrace.Balanced.Tensor (ZMod n) (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n) ((WeilConjectures.CurveTrace.FrameShriek.descendedRightModel c U R n hn).X i) N)
  exact ⟨WeilConjectures.CurveTrace.Balanced.finite_tensor, WeilConjectures.CurveTrace.Balanced.projective_tensor⟩

end Coefficient

variable (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) [Finite Q]

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  ((WeilConjectures.CurveTrace.TensorHom.tensorFunctor (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) Q).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedTensorHomIso :
    (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn Q)) ≅ WeilConjectures.CurveTrace.FrameShriek.descendedHomModel c U R n hn Q := by
  let (i : ℤ) : Finite ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) :=
    WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_finite c U R n hn i
  let (i : ℤ) : Module.Finite (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) := Module.Finite.of_finite
  let (i : ℤ) : Module.Projective (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)
      ((WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn).X i) := WeilConjectures.CurveTrace.FrameShriek.descendedPerfect_projective c U R n hn i
  exact WeilConjectures.CurveTrace.TensorHom.complexIso (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) Q (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectComplex c U R n hn)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedTensorDerivedIso :
    DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus
        (WeilConjectures.CurveTrace.FrameShriek.descendedHomCoefficients c U R n Q)))) ≅
      DerivedCategory.Q.obj
        (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn Q)) :=
  WeilConjectures.CurveTrace.FrameShriek.descendedHomDerivedIso c U R n hn Q ≪≫
    DerivedCategory.Q.mapIso (WeilConjectures.CurveTrace.FrameShriek.descendedTensorHomIso c U R n hn Q).symm

variable (p : ℕ) [Fact p.Prime] [CharP k p]

def _root_.WeilConjectures.CurveTrace.FrameShriek.descendedTensorFrobenius : End (WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn Q) :=
  ((WeilConjectures.CurveTrace.TensorHom.tensorFunctor (ZMod n) (WeilConjectures.CurveTrace.FrameCover.Group M) Q).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectFrobenius c U R n hn p)

end WeilConjectures.CurveTrace.FrameShriek

end


