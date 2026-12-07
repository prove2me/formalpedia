-- Prove2me | Definitions.hex_7c.hex_09.Def_WeilConjectures_CurveTrace_ConstantBaseChangeComplement
-- name    : WeilConjectures_CurveTrace_ConstantBaseChangeComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:10.147571+00:00
-- url     : https://prove2.me/theorems/7c09b145-0f06-5a37-809c-7b7071837607
-- title:
--   Compatibilities of the canonical maps of constant sheaves with composition, restriction to étale objects and base change
-- statement:
--   Sheaves are abelian sheaves on small étale sites; $\underline A$ is the constant sheaf of an abelian group $A$, `constIso f A` the isomorphism $f^*\underline A\cong\underline A$, and `can f A` the canonical map $\underline A\to f_*\underline A$ adjoint to it. For an étale morphism $a$, $a^{\mathrm r}$ is restriction along $a$.
--
--   - `constIso_comp_hom`: for $f\colon X\to Y$, $g\colon Y\to Z$, the isomorphisms `constIso` for $g$ (pulled back along $f$) and $f$ compose to the one for $f\,;g$, through $(f\,;g)^*\cong f^*g^*$.
--   - `restrUnit_pullback`: for an étale morphism $i\colon U\to X$, the unit of the adjunction (restriction, $i_*$), followed by the identification of restriction with pullback, is the unit of $(i^*,i_*)$.
--   - `can_theta_flip`: for a cartesian square with $a\colon Y\to C$, $\beta\colon C\to C$, $\beta'\colon Y\to Y$ (so $\beta'\,;a=a\,;\beta$), the canonical maps of constant sheaves along $\beta$ then $a$, followed by the map `bcTheta` of the flipped square, equal the canonical maps along $a$ then $\beta'$.
--
--   Assume moreover that $a$ is étale.
--
--   - `mate_site`: an identity between morphisms of iterated fibre products, relating the pasted cartesian square to the comparison `bcTauLeft` of the flipped square. This statement does not require $a$ to be étale.
--   - `restrCart_mate`: for a sheaf $N$ on $C$, the unit $\beta_*N\to a_*a^{\mathrm r}\beta_*N$ followed by $a_*$ of the isomorphism $a^{\mathrm r}\beta_*\cong\beta'_*a^{\mathrm r}$ equals $\beta_*$ of the unit of $N$ followed by `bcTheta` of the flipped square.
--   - `restrUnit_constIso`: the unit $\underline A_C\to a_*a^{\mathrm r}\underline A_C$ is the canonical map along $a$ followed by $a_*$ of the isomorphism $\underline A_Y\cong a^{\mathrm r}\underline A_C$ (`restrConstIso`).
--   - `restr_can_cart`: the restriction along $a$ of the canonical map along $\beta$ corresponds, through that isomorphism and $a^{\mathrm r}\beta_*\cong\beta'_*a^{\mathrm r}$, to the canonical map along $\beta'$.
--
--   All declarations are in the namespace `ConstantBaseChange`.
--
--   **Formalization Note.** Schemes are in universe $0$ and $A$ in universe $1$. A local notation abbreviates the pullback–pushforward adjunction. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Etale a]` is not a hypothesis of `mate_site`.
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_20.hex_df.Def_WeilConjectures_CurveTrace_PerfectSectionsPullbackComposition
import Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_b8.hex_79.Def_WeilConjectures_Etale_BaseChangePaste
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_ef.hex_79.Thm_WeilConjectures_CurveTrace_ConstantBaseChange_bcMap_const
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ConstantBaseChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.constIso_comp_hom {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Ab.{1}) :
    (FiniteFields.Etale.smallEtalePullback f).map (WeilConjectures.Etale.constIso g A).hom ≫ (WeilConjectures.Etale.constIso f A).hom =
      (FiniteFields.Etale.smallEtalePullbackComp f g).inv.app (WeilConjectures.Etale.const Z A) ≫ (WeilConjectures.Etale.constIso (f ≫ g) A).hom := by
  have e := WeilConjectures.CurveTrace.constIso_comp_inv f g A
  rw [← cancel_epi ((FiniteFields.Etale.smallEtalePullbackComp f g).hom.app (WeilConjectures.Etale.const Z A)), Iso.hom_inv_id_app_assoc]
  rw [← cancel_epi (WeilConjectures.Etale.constIso (f ≫ g) A).inv, Iso.inv_hom_id, ← reassoc_of% e,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_pullback {U X : Scheme.{0}} (i : U ⟶ X) [Etale i] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    (WeilConjectures.Etale.restrAdj i).unit.app F ≫ (FiniteFields.Etale.smallEtalePushforward i).map ((WeilConjectures.Etale.restrIsoPullback i).hom.app F) =
      (adj i).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ F


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.can_theta_flip {C Y : Scheme.{0}} {a : Y ⟶ C} {β : C ⟶ C} {β' : Y ⟶ Y}
    (H : IsPullback β' a a β) (A : Ab.{1}) :
    WeilConjectures.CurveTrace.ConstantBaseChange.can β A ≫ (FiniteFields.Etale.smallEtalePushforward β).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A) ≫ (WeilConjectures.Etale.bcTheta H.flip).app (WeilConjectures.Etale.const Y A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can a A ≫ (FiniteFields.Etale.smallEtalePushforward a).map (WeilConjectures.CurveTrace.ConstantBaseChange.can β' A) := by
  have t := WeilConjectures.Etale.bcMap_transpose H.flip (WeilConjectures.Etale.const C A)
  have nθ := (WeilConjectures.Etale.bcTheta H.flip).naturality (WeilConjectures.Etale.constIso a A).hom
  have nu := (adj a).unit.naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can β A)
  have bc := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward a).map z) (WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const H.flip A)
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map, Functor.id_obj, CategoryTheory.Functor.map_comp,
    Category.assoc] at t nθ nu bc ⊢
  rw [nθ, reassoc_of% t, reassoc_of% nu, bc]

section Mate

variable {C Y : Scheme.{0}} {a : Y ⟶ C} [Etale a] {β : C ⟶ C} {β' : Y ⟶ Y} (H : IsPullback β' a a β)

omit [Etale a] in

theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.mate_site {V : Scheme.{0}} (v : V ⟶ C) :
    ((IsPullback.of_hasPullback (pullback.snd v a) β').paste_vert H).isoPullback.hom ≫
      pullback.lift (pullback.fst _ β ≫ pullback.fst v a) (pullback.snd _ β) (by
        rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc]
        exact pullback.condition) =
    WeilConjectures.Etale.bcTauLeft H.flip v ≫ pullback.fst (pullback.snd v β) a := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc, WeilConjectures.Etale.bcTauLeft_fst_fst]
  · simp only [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd, WeilConjectures.Etale.bcTauLeft_fst_snd]


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.restrCart_mate (N : FiniteFields.Etale.SmallEtaleAbelianSheaf C) :
    (WeilConjectures.Etale.restrAdj a).unit.app ((FiniteFields.Etale.smallEtalePushforward β).obj N) ≫
        (FiniteFields.Etale.smallEtalePushforward a).map
          ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a H).hom.app N) =
      (FiniteFields.Etale.smallEtalePushforward β).map ((WeilConjectures.Etale.restrAdj a).unit.app N) ≫ (WeilConjectures.Etale.bcTheta H.flip).app ((WeilConjectures.Etale.restr a).obj N) := by
  ext V : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, WeilConjectures.Etale.push_map_app,
    WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCart_hom_app]
  erw [WeilConjectures.Etale.bcTheta_app]
  change N.obj.map _ ≫ N.obj.map _ = N.obj.map _ ≫ N.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianSiteIso, NatIso.ofComponents_hom_app,
    WeilConjectures.Etale.etaleMap_map_left, FiniteFields.Etale.smallEtaleBaseChange, WeilConjectures.Etale.bcTau, WeilConjectures.Etale.etaleMapAdj]
  simp only [MorphismProperty.Over.isoMk_hom_left, MorphismProperty.Over.pullback_map_left]
  dsimp only [MorphismProperty.Over.homMk]
  exact WeilConjectures.CurveTrace.ConstantBaseChange.mate_site H (unop V).hom

theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_constIso (A : Ab.{1}) :
    (WeilConjectures.Etale.restrAdj a).unit.app (WeilConjectures.Etale.const C A) = WeilConjectures.CurveTrace.ConstantBaseChange.can a A ≫ (FiniteFields.Etale.smallEtalePushforward a).map (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).hom := by
  have e : (WeilConjectures.Etale.restrAdj a).unit.app (WeilConjectures.Etale.const C A) ≫ (FiniteFields.Etale.smallEtalePushforward a).map (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).inv =
      WeilConjectures.CurveTrace.ConstantBaseChange.can a A := by
    rw [Iso.symm_inv, Iso.trans_hom, Iso.app_hom, CategoryTheory.Functor.map_comp, ← Category.assoc,
      WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_pullback]
    rfl
  rw [← e, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.restr_can_cart (A : Ab.{1}) :
    (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).hom ≫ (WeilConjectures.Etale.restr a).map (WeilConjectures.CurveTrace.ConstantBaseChange.can β A) ≫
        (WeilConjectures.CurveTrace.ParallelComponents.Pasting.restrCartesianPushforwardIso a β β' a H).hom.app (WeilConjectures.Etale.const C A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can β' A ≫ (FiniteFields.Etale.smallEtalePushforward β').map (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).hom := by
  rw [← cancel_epi (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).inv, Iso.inv_hom_id_assoc]
  apply ((WeilConjectures.Etale.restrAdj a).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  have u1 := (WeilConjectures.Etale.restrAdj a).unit.naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can β A)
  have m := WeilConjectures.CurveTrace.ConstantBaseChange.restrCart_mate H (WeilConjectures.Etale.const C A)
  have hη := WeilConjectures.CurveTrace.ConstantBaseChange.restrUnit_constIso (a := a) A
  have hη' : (WeilConjectures.Etale.restrAdj a).unit.app (WeilConjectures.Etale.const C A) ≫ (FiniteFields.Etale.smallEtalePushforward a).map (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).inv =
      WeilConjectures.CurveTrace.ConstantBaseChange.can a A := by
    rw [hη, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have nθ := (WeilConjectures.Etale.bcTheta H.flip).naturality (WeilConjectures.CurveTrace.ConstantBaseChange.restrConstIso (a := a) A).hom
  have gf := WeilConjectures.CurveTrace.ConstantBaseChange.can_theta_flip H A
  have hηβ := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward β).map z) hη
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map, Functor.id_obj, CategoryTheory.Functor.map_comp,
    Category.assoc] at u1 m hη' nθ gf hηβ ⊢
  rw [← reassoc_of% u1, m, hηβ, Category.assoc, Category.assoc, nθ, reassoc_of% gf, reassoc_of% hη']

end Mate

end WeilConjectures.CurveTrace.ConstantBaseChange

end


