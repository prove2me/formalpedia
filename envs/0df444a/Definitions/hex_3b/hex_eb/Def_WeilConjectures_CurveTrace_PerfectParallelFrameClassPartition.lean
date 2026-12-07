-- Prove2me | Definitions.hex_3b.hex_eb.Def_WeilConjectures_CurveTrace_PerfectParallelFrameClassPartition
-- name    : WeilConjectures_CurveTrace_PerfectParallelFrameClassPartition
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:54.488143+00:00
-- url     : https://prove2.me/theorems/3bebf869-9fa6-5931-9574-abc16a2166ff
-- title:
--   Geometric points of a frame cover fixed by a deck transformation composed with a power of Frobenius, sorted by fixed points of the base and conjugacy conditions
-- statement:
--   Let $k$ be a finite field with $p^e$ elements and algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a $k$-scheme, $L$ an abelian sheaf on the small étale site of $X$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$ with total space $P$, $G=\operatorname{Aut}(M)$ and $r$ a natural number. Base points are the $\bar k$-points of $X_{\bar k}$ and cover points those of $P_{\bar k}$.
--
--   - `FrameClass.baseFrobeniusPower`, `FrameClass.baseFixed`: the $r$-th power of the Frobenius permutation of base points, and its set of fixed points (abbreviations).
--   - `FrameClass.mixedPoints`: for $g\in G$, the permutation of cover points by the deck transformation of $g$ and the $r$-th power of Frobenius (an abbreviation).
--   - `FrameClass.fieldPower`: the corresponding automorphism of $\operatorname{Spec}\bar k$ (an abbreviation); `fixed_underlying`: it fixes the morphism $\operatorname{Spec}\bar k\to X$ underlying a fixed base point.
--   - `FrameClass.pointDisplacement`: for a fixed base point $x$, the element $d_x\in G$ measuring the action of that automorphism on a chosen point of $P$ above $x$.
--   - `FrameClass.mixed_projection`: `mixedPoints g` lies over `baseFrobeniusPower`.
--   - `FrameClass.geometricFibreEquiv`, `geometricFibreEquiv_val`: the bijection between cover points above a base point $x$ and points of $P$ over the underlying morphism of $x$.
--   - `FrameClass.actualReturn`, `geometricFibreEquiv_mixed`: the map induced by `mixedPoints g` on the cover points above a fixed base point, and its identification with the map `fibreMixed g` on the fibre of $P$.
--   - `FrameClass.mixedFixedPointEquiv`: a bijection between the fixed points of `mixedPoints g` and the set of pairs $(x,h)$ with $x$ a fixed base point and $h\in G$ such that $d_x=h\,g^{-1}h^{-1}$.
--
--   **Formalization Note.** Schemes, $k$, $M$ are in universe $0$; the cardinality hypothesis is `Nat.card k = p ^ e`. The displacement depends on the chosen lifts `chosenLift`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `fieldPower`, `geometricFibreEquiv`; `[Finite M]` is not a hypothesis of `mixedPoints`; `[CharP k p]` is not a hypothesis of `geometricFibreEquiv`, `geometricFibreEquiv_val`; `(he : Nat.card k = p ^ e)` is not a hypothesis of `fieldPower`, `geometricFibreEquiv`, `geometricFibreEquiv_val`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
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
import Mathlib.Algebra.Group.Conj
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
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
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
import Mathlib.Data.Fintype.BigOperators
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
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_ee.hex_01.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFactors
import Definitions.hex_57.hex_96.Def_WeilConjectures_CurveTrace_PerfectParallelFrameClassFibre
import Definitions.hex_22.hex_9d.Def_WeilConjectures_CurveTrace_PerfectParallelFrameClassPoints
import Definitions.hex_82.hex_b0.Def_WeilConjectures_CurveTrace_PerfectParallelFrameClassWeighted
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameClass

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]
  (e : ℕ) (he : Nat.card k = p ^ e) (r : ℕ)

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.baseFrobeniusPower : Equiv.Perm (WeilConjectures.CurveTrace.FrameClass.basePoints c) :=
  WeilConjectures.CurveTrace.descendedPointFrobeniusPermutation p c e he ^ r

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.baseFixed := Function.fixedPoints (WeilConjectures.CurveTrace.FrameClass.baseFrobeniusPower c p e he r)

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.mixedPoints (g : WeilConjectures.CurveTrace.FrameCover.Group M) :=
  WeilConjectures.CurveTrace.ParallelComponents.geometricFrameMixedPoints c R p e he g.toAdd r

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.fieldPower : Aut (Spec (.of (AlgebraicClosure k))) :=
  (WeilConjectures.CurveTrace.FrameClass.pointFieldAutomorphism (k := k) p e ^ r).symm

theorem _root_.WeilConjectures.CurveTrace.FrameClass.fixed_underlying (x : WeilConjectures.CurveTrace.FrameClass.baseFixed c p e he r) :
    (WeilConjectures.CurveTrace.FrameClass.fieldPower (k := k) p e r).hom ≫ WeilConjectures.CurveTrace.FrameClass.underlying c x.val = WeilConjectures.CurveTrace.FrameClass.underlying c x.val :=
  (WeilConjectures.CurveTrace.FrameClass.underlying_frobenius_pow c p e he r x.val).symm.trans (congrArg (WeilConjectures.CurveTrace.FrameClass.underlying c) x.property)

def _root_.WeilConjectures.CurveTrace.FrameClass.pointDisplacement (x : WeilConjectures.CurveTrace.FrameClass.baseFixed c p e he r) : WeilConjectures.CurveTrace.FrameCover.Group M :=
  WeilConjectures.CurveTrace.FrameClass.displacement R (WeilConjectures.CurveTrace.FrameClass.underlying c x.val) (WeilConjectures.CurveTrace.FrameClass.fieldPower (k := k) p e r)
    (WeilConjectures.CurveTrace.FrameClass.fixed_underlying c p e he r x) (WeilConjectures.CurveTrace.FrameClass.chosenLift c R x.val)

theorem _root_.WeilConjectures.CurveTrace.FrameClass.mixed_projection (g : WeilConjectures.CurveTrace.FrameCover.Group M) (t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R) :
    WeilConjectures.CurveTrace.FrameClass.basePointOf c R (WeilConjectures.CurveTrace.FrameClass.mixedPoints c R p e he r g t) =
      (WeilConjectures.CurveTrace.FrameClass.baseFrobeniusPower c p e he r) (WeilConjectures.CurveTrace.FrameClass.basePointOf c R t) := by
  apply WeilConjectures.CurveTrace.FrameClass.underlying_injective c
  rw [WeilConjectures.CurveTrace.FrameClass.basePointOf_underlying, WeilConjectures.CurveTrace.FrameClass.underlying_mixed, WeilConjectures.CurveTrace.FrameClass.underlying_frobenius_pow, WeilConjectures.CurveTrace.FrameClass.basePointOf_underlying]
  have hd : (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr g.toAdd).left ≫ R.P.hom = R.P.hom :=
    MorphismProperty.Over.w (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr g.toAdd)
  simp only [Category.assoc, hd]


def _root_.WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv (x : WeilConjectures.CurveTrace.FrameClass.basePoints c) :
    {t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R // WeilConjectures.CurveTrace.FrameClass.basePointOf c R t = x} ≃ WeilConjectures.Etale.FibPt R.P.hom (WeilConjectures.CurveTrace.FrameClass.underlying c x) :=
  ((WeilConjectures.CurveTrace.FrameClass.totalPointEquiv c R).subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype x)

@[simp] theorem _root_.WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv_val (x : WeilConjectures.CurveTrace.FrameClass.basePoints c)
    (t : {t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R // WeilConjectures.CurveTrace.FrameClass.basePointOf c R t = x}) :
    (WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x t).val = WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) t.val := by
  rcases t with ⟨t, ht⟩
  subst x
  rfl

abbrev _root_.WeilConjectures.CurveTrace.FrameClass.actualReturn (g : WeilConjectures.CurveTrace.FrameCover.Group M) (x : WeilConjectures.CurveTrace.FrameClass.baseFixed c p e he r) :=
  WeilConjectures.CurveTrace.ParallelComponents.returnMap (WeilConjectures.CurveTrace.FrameClass.basePointOf c R) (WeilConjectures.CurveTrace.FrameClass.mixedPoints c R p e he r g)
    (WeilConjectures.CurveTrace.FrameClass.baseFrobeniusPower c p e he r)
    (WeilConjectures.CurveTrace.FrameClass.mixed_projection c R p e he r g) x.val x.property

theorem _root_.WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv_mixed (g : WeilConjectures.CurveTrace.FrameCover.Group M) (x : WeilConjectures.CurveTrace.FrameClass.baseFixed c p e he r)
    (t : {t : WeilConjectures.CurveTrace.FrameClass.coverPoints c R // WeilConjectures.CurveTrace.FrameClass.basePointOf c R t = x.val}) :
    WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val (WeilConjectures.CurveTrace.FrameClass.actualReturn c R p e he r g x t) =
      WeilConjectures.CurveTrace.FrameClass.fibreMixed R (WeilConjectures.CurveTrace.FrameClass.underlying c x.val) (WeilConjectures.CurveTrace.FrameClass.fieldPower (k := k) p e r)
        (WeilConjectures.CurveTrace.FrameClass.fixed_underlying c p e he r x) g (WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val t) := by
  apply Subtype.ext
  rw [WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv_val]
  change WeilConjectures.CurveTrace.FrameClass.underlying (R.P.hom ≫ c) (WeilConjectures.CurveTrace.FrameClass.mixedPoints c R p e he r g t.val) =
    ((WeilConjectures.CurveTrace.FrameClass.fieldPower (k := k) p e r).hom ≫
      (WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val t).val) ≫ (WeilConjectures.CurveTrace.FrameCover.deck R.toRelRepr g.toAdd).left
  rw [WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv_val, WeilConjectures.CurveTrace.FrameClass.underlying_mixed]
  simp only [WeilConjectures.CurveTrace.FrameClass.fieldPower, Iso.symm_hom, WeilConjectures.CurveTrace.FrameClass.underlying, Category.assoc]


def _root_.WeilConjectures.CurveTrace.FrameClass.mixedFixedPointEquiv (g : WeilConjectures.CurveTrace.FrameCover.Group M) :
    Function.fixedPoints (WeilConjectures.CurveTrace.FrameClass.mixedPoints c R p e he r g) ≃
      Σ x : WeilConjectures.CurveTrace.FrameClass.baseFixed c p e he r,
        {h : WeilConjectures.CurveTrace.FrameCover.Group M // WeilConjectures.CurveTrace.FrameClass.pointDisplacement c R p e he r x = h * g⁻¹ * h⁻¹} :=
  (WeilConjectures.CurveTrace.ParallelComponents.fixedPointComponents (WeilConjectures.CurveTrace.FrameClass.basePointOf c R) (WeilConjectures.CurveTrace.FrameClass.mixedPoints c R p e he r g)
      (WeilConjectures.CurveTrace.FrameClass.baseFrobeniusPower c p e he r) (WeilConjectures.CurveTrace.FrameClass.mixed_projection c R p e he r g)).trans
    (Equiv.sigmaCongrRight fun x =>
      ((WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val).subtypeEquiv (fun t => by
        change WeilConjectures.CurveTrace.FrameClass.actualReturn c R p e he r g x t = t ↔
          WeilConjectures.CurveTrace.FrameClass.fibreMixed R (WeilConjectures.CurveTrace.FrameClass.underlying c x.val) (WeilConjectures.CurveTrace.FrameClass.fieldPower (k := k) p e r)
            (WeilConjectures.CurveTrace.FrameClass.fixed_underlying c p e he r x) g (WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val t) =
              WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val t
        rw [← WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv_mixed, (WeilConjectures.CurveTrace.FrameClass.geometricFibreEquiv c R x.val).injective.eq_iff])).trans
        (WeilConjectures.CurveTrace.FrameClass.fibreFixedEquiv R (WeilConjectures.CurveTrace.FrameClass.underlying c x.val) (WeilConjectures.CurveTrace.FrameClass.fieldPower (k := k) p e r)
          (WeilConjectures.CurveTrace.FrameClass.fixed_underlying c p e he r x) (WeilConjectures.CurveTrace.FrameClass.chosenLift c R x.val) g))

end WeilConjectures.CurveTrace.FrameClass

end


