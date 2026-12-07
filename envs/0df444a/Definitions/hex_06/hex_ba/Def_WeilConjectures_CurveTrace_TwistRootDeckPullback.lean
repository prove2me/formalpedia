-- Prove2me | Definitions.hex_06.hex_ba.Def_WeilConjectures_CurveTrace_TwistRootDeckPullback
-- name    : WeilConjectures_CurveTrace_TwistRootDeckPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:11.357432+00:00
-- url     : https://prove2.me/theorems/06bab7ef-6e70-5723-b957-933b9a6dd17c
-- title:
--   The action of an automorphism of an étale cover on its regular sheaf, expressed through the canonical maps of constant sheaves
-- statement:
--   Sheaves are abelian sheaves on small étale sites; `can f A` is the canonical map $\underline A\to f_*\underline A$ of constant sheaves, and for a cartesian square `bcTheta` is the natural map between the two composites of pushforwards around the square. Let $X$ be a scheme, $P\to X$ an étale $X$-scheme, $g$ an automorphism of $P$ over $X$ and $A$ an abelian group. The regular sheaf of $P$ is the pushforward to $X$ of the sheaf of locally constant $A$-valued functions on $P$, identified with $P_*\underline A_P$ by `regularSheafIso`.
--
--   - `deck_left_isIso`: the underlying morphism of schemes of $g$ is an isomorphism (instance).
--   - `deck_isPullback`: the square formed by $g$, the structure maps of $P$ and $\mathrm{id}_X$ is cartesian.
--   - `deckMap`: the morphism from the sheaf of locally constant functions on $P$ to its pushforward along $g$, given by composition with the projections.
--   - `action_eq`: the action of $g$ on the regular sheaf is $P_*$ of `deckMap`, followed by `bcTheta` of that square and $(\mathrm{id}_X)_*\cong\mathrm{Id}$.
--   - `can_sections`, `unit_phiLC`: the canonical map along a morphism, and the comparison between the constant sheaf and locally constant functions, are compatible with the units of the constant sheaf adjunctions on global sections.
--   - `phiLC_deckMap`: the comparison from the constant sheaf to locally constant functions intertwines the canonical map along $g$ with `deckMap`.
--   - `regular_deck`: under $\text{regular sheaf}\cong P_*\underline A_P$, the action of $g$ is $P_*$ of the canonical map along $g$, followed by `bcTheta` and $(\mathrm{id}_X)_*\cong\mathrm{Id}$.
--
--   All declarations are in the namespace `GaloisPush`.
--
--   **Formalization Note.** Schemes are in universe $0$, $A$ in universe $1$; the action is indexed by the opposite group `(Aut P)ᵐᵒᵖ`.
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
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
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
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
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
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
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
import Mathlib.CategoryTheory.Conj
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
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
import Mathlib.Logic.Function.Iterate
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
import Mathlib.RingTheory.Finiteness.Prod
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
import Mathlib.Tactic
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
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_7c.hex_20.Def_FiniteFields_Etale_ConstantPullbackComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_2c.hex_9c.Def_FiniteFields_Etale_FunctorialityComplement
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_e8.hex_bb.Def_WeilConjectures_CurveTrace_ShriekCartesianIdentity
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

open WeilConjectures.CurveTrace.ConstantBaseChange

namespace WeilConjectures.CurveTrace.GaloisPush

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction

variable {X : Scheme.{0}} (P : X.Etale) (A : Ab.{1})

instance _root_.WeilConjectures.CurveTrace.GaloisPush.deck_left_isIso (g : Aut P) : IsIso g.hom.left :=
  Functor.map_isIso (MorphismProperty.Over.forget _ _ X ⋙ Over.forget X) g.hom


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.deck_isPullback (g : Aut P) : IsPullback g.hom.left P.hom P.hom (𝟙 X) :=
  haveI : IsIso (𝟙 X) := IsIso.id X
  IsPullback.of_horiz_isIso ⟨(MorphismProperty.Over.w g.hom).trans (Category.comp_id _).symm⟩


def _root_.WeilConjectures.CurveTrace.GaloisPush.deckMap (g : Aut P) : WeilConjectures.Etale.LocConstU.LC (X := P.left) A ⟶ (FiniteFields.Etale.smallEtalePushforward g.hom.left).obj (WeilConjectures.Etale.LocConstU.LC A) :=
  ObjectProperty.homMk
    { app W := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (pullback.fst W.unop.hom g.hom.left).base.hom)
      naturality W W' f := by
        ext s
        change LocallyConstant (W.unop.left : Scheme) A at s
        apply LocallyConstant.ext
        intro x
        change s (f.unop.left (pullback.fst W'.unop.hom g.hom.left x)) =
          s (pullback.fst W.unop.hom g.hom.left (((FiniteFields.Etale.smallEtaleBaseChange g.hom.left).map f.unop).left x))
        congr 1
        change (pullback.fst W'.unop.hom g.hom.left ≫ f.unop.left) x =
          (((FiniteFields.Etale.smallEtaleBaseChange g.hom.left).map f.unop).left ≫ pullback.fst W.unop.hom g.hom.left) x
        congr 1
        simp [FiniteFields.Etale.smallEtaleBaseChange, MorphismProperty.Over.pullback_map_left] }


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.action_eq (g : Aut P) :
    WeilConjectures.CurveTrace.GaloisPush.action P A (MulOpposite.op g) = (FiniteFields.Etale.smallEtalePushforward P.hom).map (WeilConjectures.CurveTrace.GaloisPush.deckMap P A g) ≫
      (WeilConjectures.Etale.bcTheta (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g)).app (WeilConjectures.Etale.LocConstU.LC A) ≫
      (FiniteFields.Etale.smallEtalePushforwardId X).hom.app ((FiniteFields.Etale.smallEtalePushforward P.hom).obj (WeilConjectures.Etale.LocConstU.LC A)) := by
  apply Sheaf.hom_ext
  ext V s
  change LocallyConstant (pullback V.unop.hom P.hom : Scheme) A at s
  apply LocallyConstant.ext
  intro x
  have key : WeilConjectures.CurveTrace.GaloisPush.deckBaseChange P g V.unop = ((FiniteFields.Etale.smallEtaleBaseChange P.hom).map
      ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv.app V.unop)).left ≫ WeilConjectures.Etale.bcTauLeft (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g) V.unop.hom ≫
        pullback.fst (pullback.snd V.unop.hom P.hom) g.hom.left := by
    dsimp only [FiniteFields.Etale.smallEtaleBaseChange, id]
    erw [MorphismProperty.Over.pullback_map_left]
    apply pullback.hom_ext
    · simp only [WeilConjectures.CurveTrace.GaloisPush.deckBaseChange, WeilConjectures.Etale.bcTauLeft, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      erw [pullback.lift_fst_assoc, WeilConjectures.CurveTrace.ParallelComponents.Pasting.baseChangeId_inv_left]
      simp
    · simp only [WeilConjectures.CurveTrace.GaloisPush.deckBaseChange, WeilConjectures.Etale.bcTauLeft, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
      erw [pullback.lift_snd_assoc]
      rfl
  change s (WeilConjectures.CurveTrace.GaloisPush.deckBaseChange P g V.unop x) = s (pullback.fst (pullback.snd V.unop.hom P.hom) g.hom.left (WeilConjectures.Etale.bcTauLeft
    (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g) V.unop.hom
    (((FiniteFields.Etale.smallEtaleBaseChange P.hom).map ((FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv.app V.unop)).left x)))
  rw [key]
  rfl

section Sections


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.can_sections {Y Z : Scheme.{0}} (f : Y ⟶ Z) (B : Ab.{1}) :
    (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Z) Ab.{1} terminalIsTerminal).unit.app B ≫
        ((sheafSections (FiniteFields.Etale.smallEtaleSiteTopology Z) Ab.{1}).obj (op (⊤_ FiniteFields.Etale.SmallEtaleSite Z))).map (WeilConjectures.CurveTrace.ConstantBaseChange.can f B) ≫
        (FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso f).hom.app (WeilConjectures.Etale.const Y B) =
      (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).unit.app B := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app (FiniteFields.Etale.smallEtalePullbackConstantAdjunction f)
    (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal) B
  have e : (FiniteFields.Etale.smallEtalePullbackConstantAdjunction f).leftAdjointUniq
      (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal) =
      FiniteFields.Etale.smallEtalePullbackConstantIso f := rfl
  rw [e] at h
  have h' := (Adjunction.homEquiv_unit (FiniteFields.Etale.smallEtalePullbackConstantAdjunction f) B (WeilConjectures.Etale.const Y B)
    ((FiniteFields.Etale.smallEtalePullbackConstantIso f).hom.app B)).trans h
  have h'' : (((constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Z) Ab.{1} terminalIsTerminal).comp (adj f)).ofNatIsoRight
      (FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso f)).homEquiv B (WeilConjectures.Etale.const Y B)
        ((FiniteFields.Etale.smallEtalePullbackConstantIso f).hom.app B) =
      (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).unit.app B := h'
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_unit, Adjunction.comp_unit_app] at h''
  rw [← h'']
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rfl


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.unit_phiLC {Y : Scheme.{0}} (B : Ab.{1}) :
    (constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1} terminalIsTerminal).unit.app B ≫
        ((sheafSections (FiniteFields.Etale.smallEtaleSiteTopology Y) Ab.{1}).obj (op (⊤_ FiniteFields.Etale.SmallEtaleSite Y))).map (WeilConjectures.Etale.LocConstU.phiLC B) =
      (WeilConjectures.Etale.LocConstU.psiLC (X := Y) B).app (op (⊤_ FiniteFields.Etale.SmallEtaleSite Y)) := by
  have h := congrArg (fun φ => φ.app (op (⊤_ FiniteFields.Etale.SmallEtaleSite Y))) (WeilConjectures.Etale.LocConstU.toSheafify_phiLC (X := Y) B)
  simp only [NatTrans.comp_app] at h
  simp only [constantSheafAdj, Adjunction.comp_unit_app]
  have u : (constantPresheafAdj Ab.{1} (terminalIsTerminal (C := FiniteFields.Etale.SmallEtaleSite Y))).unit.app B = 𝟙 _ := by
    simp [constantPresheafAdj]
  rw [u]
  refine (Category.assoc _ _ _).trans ((Category.id_comp _).trans ?_)
  exact h


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.phiLC_deckMap (g : Aut P) :
    WeilConjectures.Etale.LocConstU.phiLC A ≫ WeilConjectures.CurveTrace.GaloisPush.deckMap P A g = WeilConjectures.CurveTrace.ConstantBaseChange.can g.hom.left A ≫ (FiniteFields.Etale.smallEtalePushforward g.hom.left).map (WeilConjectures.Etale.LocConstU.phiLC A) := by
  apply ((constantSheafAdj (FiniteFields.Etale.smallEtaleSiteTopology P.left) Ab.{1} terminalIsTerminal).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply (cancel_mono ((FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso g.hom.left).hom.app (WeilConjectures.Etale.LocConstU.LC A))).1
  have n := (FiniteFields.Etale.smallEtalePushforwardTerminalSectionsIso g.hom.left).hom.naturality (WeilConjectures.Etale.LocConstU.phiLC A)
  have cs := WeilConjectures.CurveTrace.GaloisPush.can_sections g.hom.left A
  have up := WeilConjectures.CurveTrace.GaloisPush.unit_phiLC (Y := P.left) A
  simp only [Functor.comp_map, CategoryTheory.Functor.map_comp, Category.assoc] at n cs ⊢
  rw [n, reassoc_of% cs, reassoc_of% up, up]
  ext a
  apply LocallyConstant.ext
  intro x
  rfl


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.regular_deck (g : Aut P) :
    (WeilConjectures.CurveTrace.GaloisPush.regularSheafIso P A).hom ≫ WeilConjectures.CurveTrace.GaloisPush.action P A (MulOpposite.op g) ≫ (WeilConjectures.CurveTrace.GaloisPush.regularSheafIso P A).inv =
      (FiniteFields.Etale.smallEtalePushforward P.hom).map (WeilConjectures.CurveTrace.ConstantBaseChange.can g.hom.left A) ≫
        (WeilConjectures.Etale.bcTheta (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g)).app (WeilConjectures.Etale.const P.left A) ≫
        (FiniteFields.Etale.smallEtalePushforwardId X).hom.app ((FiniteFields.Etale.smallEtalePushforward P.hom).obj (WeilConjectures.Etale.const P.left A)) := by
  rw [← Category.assoc, Iso.comp_inv_eq, WeilConjectures.CurveTrace.GaloisPush.action_eq]
  have nI : (FiniteFields.Etale.smallEtalePushforwardId X).hom.app ((FiniteFields.Etale.smallEtalePushforward P.hom).obj (WeilConjectures.Etale.const P.left A)) ≫
      (FiniteFields.Etale.smallEtalePushforward P.hom).map (WeilConjectures.Etale.LocConstU.phiLC A) =
      (FiniteFields.Etale.smallEtalePushforward (𝟙 X)).map ((FiniteFields.Etale.smallEtalePushforward P.hom).map (WeilConjectures.Etale.LocConstU.phiLC A)) ≫
        (FiniteFields.Etale.smallEtalePushforwardId X).hom.app ((FiniteFields.Etale.smallEtalePushforward P.hom).obj (WeilConjectures.Etale.LocConstU.LC A)) :=
    ((FiniteFields.Etale.smallEtalePushforwardId X).hom.naturality ((FiniteFields.Etale.smallEtalePushforward P.hom).map (WeilConjectures.Etale.LocConstU.phiLC A))).symm
  have nθ : (WeilConjectures.Etale.bcTheta (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g)).app (WeilConjectures.Etale.const P.left A) ≫
      (FiniteFields.Etale.smallEtalePushforward (𝟙 X)).map ((FiniteFields.Etale.smallEtalePushforward P.hom).map (WeilConjectures.Etale.LocConstU.phiLC A)) =
      (FiniteFields.Etale.smallEtalePushforward P.hom).map ((FiniteFields.Etale.smallEtalePushforward g.hom.left).map (WeilConjectures.Etale.LocConstU.phiLC A)) ≫
        (WeilConjectures.Etale.bcTheta (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g)).app (WeilConjectures.Etale.LocConstU.LC A) :=
    ((WeilConjectures.Etale.bcTheta (WeilConjectures.CurveTrace.GaloisPush.deck_isPullback P g)).naturality (WeilConjectures.Etale.LocConstU.phiLC A)).symm
  have d := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward P.hom).map z) (WeilConjectures.CurveTrace.GaloisPush.phiLC_deckMap P A g)
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at d
  simp only [WeilConjectures.CurveTrace.GaloisPush.regularSheafIso, Functor.mapIso_hom, WeilConjectures.Etale.LocConstU.constIsoLC, asIso_hom, Category.assoc]
  rw [nI, reassoc_of% nθ, reassoc_of% d]

end Sections

end WeilConjectures.CurveTrace.GaloisPush

end


