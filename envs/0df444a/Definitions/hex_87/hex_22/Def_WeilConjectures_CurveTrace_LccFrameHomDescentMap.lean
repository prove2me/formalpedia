-- Prove2me | Definitions.hex_87.hex_22.Def_WeilConjectures_CurveTrace_LccFrameHomDescentMap
-- name    : WeilConjectures_CurveTrace_LccFrameHomDescentMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:23:31.09353+00:00
-- url     : https://prove2.me/theorems/872267b3-2398-5a24-a00d-b0ef841b6c52
-- title:
--   The map from a sheaf with a finite frame cover to the sheaf of equivariant homomorphisms from its dual coefficient module into the regular sheaf
-- statement:
--   Let $X$ be a nonempty scheme, $L$ an abelian sheaf on its small étale site, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, and $n\neq0$ an integer with $n\cdot\mathrm{id}_L=0$, so that $M$ is a $\mathbb Z/n$-module with an action of $G=\operatorname{Aut}(M)$. Let $\Lambda=(\mathbb Z/n)[G]$. Let $D$ be the dual coefficient module of $R$, a finite $\Lambda$-module, and $\mathcal R$ the regular sheaf of the cover with coefficients $\mathbb Z/n$, with its $G$-action.
--
--   - `FiniteFrameCover.regularAction`: the sheaf $\mathcal R$ with its $G$-action; `FiniteFrameCover.dualAction`: the action of $G$ on $D$ (abbreviations).
--   - `FiniteFrameCover.homCoefficients`: the sheaf of additive $G$-equivariant maps from $D$ to $\mathcal R$ (an abbreviation).
--   - `FiniteFrameCover.homComponents`: the morphism from $L$ to the product of copies of $\mathcal R$ indexed by $D$, whose component at $q\in D$ is the regular map attached to the functional of $q$.
--   - `FiniteFrameCover.homComponents_condition`: this morphism satisfies the additivity and equivariance relations.
--   - `FiniteFrameCover.homDescentMap`: the resulting morphism $L\to$ `homCoefficients`.
--   - `FiniteFrameCover.homDescentMap_π`: its component at $q$ is the regular map attached to the functional of $q$.
--
--   **Formalization Note.** Schemes and $M$ are in universe $0$. The file does not state that `homDescentMap` is an isomorphism. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Nonempty X]` is not a hypothesis of `regularAction`; `[Finite M]` is not a hypothesis of `regularAction`, `dualAction`; `[NeZero n]` is not a hypothesis of `regularAction`, `dualAction`; `(hn : n • 𝟙 L = 0)` is not a hypothesis of `regularAction`.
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
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_b8.hex_30.Def_WeilConjectures_CurveTrace_LccFrameDualFunctionals
import Definitions.hex_4c.hex_5e.Def_WeilConjectures_CurveTrace_LccFrameRegularMap
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_a3.hex_be.Def_WeilConjectures_CurveTrace_PerfectFrameCanonicalFibres
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.CurveTrace.FiniteFrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [Nonempty X] {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : n • 𝟙 L = 0)

abbrev _root_.WeilConjectures.CurveTrace.FiniteFrameCover.regularAction : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) (WeilConjectures.CurveTrace.FrameCover.Group M) :=
  ⟨WeilConjectures.CurveTrace.FrameCanonical.coefficients R n, WeilConjectures.CurveTrace.FrameCanonical.action R n⟩

abbrev _root_.WeilConjectures.CurveTrace.FiniteFrameCover.dualAction := WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) (WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn)

abbrev _root_.WeilConjectures.CurveTrace.FiniteFrameCover.homCoefficients : FiniteFields.Etale.SmallEtaleAbelianSheaf X :=
  (WeilConjectures.CurveTrace.FiniteHom.functor (WeilConjectures.CurveTrace.FiniteFrameCover.dualAction R n hn)).obj (WeilConjectures.CurveTrace.FiniteFrameCover.regularAction R n)

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.homComponents : L ⟶ ∏ᶜ fun _ : WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn => WeilConjectures.CurveTrace.FrameCanonical.coefficients R n :=
  Pi.lift fun q => WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional R n hn q)

theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.homComponents_condition :
    WeilConjectures.CurveTrace.FiniteFrameCover.homComponents R n hn ≫ WeilConjectures.CurveTrace.FiniteHom.relationMap (WeilConjectures.CurveTrace.FiniteFrameCover.dualAction R n hn) (WeilConjectures.CurveTrace.FiniteFrameCover.regularAction R n) = 0 := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, WeilConjectures.CurveTrace.FiniteHom.relationMap, Pi.lift_π, zero_comp]
  cases i with
  | none =>
      simp [WeilConjectures.CurveTrace.FiniteHom.relation, WeilConjectures.CurveTrace.FiniteFrameCover.homComponents, WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional_zero, WeilConjectures.CurveTrace.FrameCover.regularMap_zero]
  | some i =>
      cases i with
      | inl qr =>
          simp only [WeilConjectures.CurveTrace.FiniteHom.relation, Preadditive.comp_sub, WeilConjectures.CurveTrace.FiniteFrameCover.homComponents, Pi.lift_π]
          rw [WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional_add R n hn qr.1 qr.2,
            WeilConjectures.CurveTrace.FrameCover.regularMap_add R.toRelRepr (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)]
          abel
      | inr gq =>
          simp only [WeilConjectures.CurveTrace.FiniteHom.relation, Preadditive.comp_sub, WeilConjectures.CurveTrace.FiniteFrameCover.homComponents,
            Pi.lift_π_assoc, Pi.lift_π]
          apply sub_eq_zero.mpr
          change WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)
              (WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional R n hn (WeilConjectures.CurveTrace.FiniteFrameCover.dualAction R n hn gq.1 gq.2)) =
            WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional R n hn gq.2) ≫
              WeilConjectures.CurveTrace.GaloisPush.action R.P (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n)
                (MulOpposite.op (WeilConjectures.CurveTrace.FrameCover.deckIso R.toRelRepr gq.1.toAdd))
          rw [WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional_action, WeilConjectures.CurveTrace.FrameCover.regularMap_deck]

def _root_.WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap : L ⟶ WeilConjectures.CurveTrace.FiniteFrameCover.homCoefficients R n hn :=
  kernel.lift (WeilConjectures.CurveTrace.FiniteHom.relationMap (WeilConjectures.CurveTrace.FiniteFrameCover.dualAction R n hn) (WeilConjectures.CurveTrace.FiniteFrameCover.regularAction R n))
    (WeilConjectures.CurveTrace.FiniteFrameCover.homComponents R n hn) (WeilConjectures.CurveTrace.FiniteFrameCover.homComponents_condition R n hn)

@[reassoc (attr := simp)] theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap_π (q : WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn) :
    WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap R n hn ≫ kernel.ι
        (WeilConjectures.CurveTrace.FiniteHom.relationMap (WeilConjectures.CurveTrace.FiniteFrameCover.dualAction R n hn) (WeilConjectures.CurveTrace.FiniteFrameCover.regularAction R n)) ≫
      Pi.π (fun _ : WeilConjectures.CurveTrace.FiniteFrameCover.dualCoefficient R n hn => WeilConjectures.CurveTrace.FrameCanonical.coefficients R n) q =
        WeilConjectures.CurveTrace.FrameCover.regularMap R.toRelRepr (WeilConjectures.Etale.TorsionColim.zmodAb.{0} n) (WeilConjectures.CurveTrace.FiniteFrameCover.dualFunctional R n hn q) := by
  unfold WeilConjectures.CurveTrace.FiniteFrameCover.homDescentMap
  rw [← Category.assoc, kernel.lift_ι]
  exact Pi.lift_π _ _

end WeilConjectures.CurveTrace.FiniteFrameCover

end


