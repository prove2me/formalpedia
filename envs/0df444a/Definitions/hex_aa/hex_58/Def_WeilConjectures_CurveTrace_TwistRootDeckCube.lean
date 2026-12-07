-- Prove2me | Definitions.hex_aa.hex_58.Def_WeilConjectures_CurveTrace_TwistRootDeckCube
-- name    : WeilConjectures_CurveTrace_TwistRootDeckCube
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:17.202179+00:00
-- url     : https://prove2.me/theorems/aa58379f-daf6-577c-8e33-7ea113edf873
-- title:
--   The endomorphism of $p_*\underline A$ induced by a self-map of the source over the base, and its compatibility with base change in a cube
-- statement:
--   Sheaves are abelian sheaves on small étale sites; `can f A` is the canonical map $\underline A\to f_*\underline A$ of constant sheaves, and for a cartesian square `bcTheta` is the natural map between the two composites of pushforwards around the square.
--
--   - `ConstantBaseChange.can_comp`: for $p\colon A'\to B'$ and $r\colon B'\to C'$, the canonical maps along $r$ then $p$ compose to the canonical map along $p\,;r$, through $r_*p_*\cong(p\,;r)_*$.
--   - `ConstantBaseChange.can_congr`: the canonical map is compatible with transport along an equality $f=f'$.
--   - `GaloisPush.bcTheta_congr`: `bcTheta` of a cartesian square is compatible with transport along equalities of two of its sides.
--   - `GaloisPush.cube_site_gen`: for schemes $T,Q,U,O$ with maps $a\colon T\to Q$, $p\colon Q\to U$, $s\colon T\to O$, $o\colon O\to U$ forming a cartesian square, and self-maps $d$ of $T$, $e$ of $Q$ over the identities of $O$, $U$ (cartesian squares) with $d\,;a=a\,;e$, an identity between the two composites of maps `bcTheta` around the resulting cube, at a sheaf $K$ on $T$.
--   - `GaloisPush.lamSq`: for $e\colon Y\to Y$ and $p\colon Y\to X$ forming a cartesian square with $p$ and $\mathrm{id}_X$, and an abelian group $A$, the endomorphism of $p_*\underline A_Y$ obtained from the canonical map along $e$, `bcTheta` of the square and $(\mathrm{id}_X)_*\cong\mathrm{Id}$.
--   - `GaloisPush.lam_theta_gen`: in the cube above, the map $p_*\underline A_Q\to o_*s_*\underline A_T$ (canonical map along $a$, then `bcTheta`) intertwines `lamSq` for $e$ with $o_*$ of `lamSq` for $d$.
--   - `GaloisPush.deck_baseChange_gen`: if moreover $p$ is finite, the pullback along $o$ of `lamSq` for $e$ corresponds, through the base change isomorphism $o^*p_*\cong s_*a^*$ and $a^*\underline A\cong\underline A$, to `lamSq` for $d$.
--
--   **Formalization Note.** Schemes are in universe $0$, $A$ in universe $1$.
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
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange
import Definitions.hex_7c.hex_09.Def_WeilConjectures_CurveTrace_ConstantBaseChangeComplement
import Definitions.hex_ea.hex_a9.Def_WeilConjectures_Etale_BaseChangePasteComplement
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_26.hex_6b.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_left
import Theorems.hex_87.hex_94.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_right
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ConstantBaseChange

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.can_comp {A' B' C' : Scheme.{0}} (p : A' ⟶ B') (r : B' ⟶ C') (A : Ab.{1}) :
    WeilConjectures.CurveTrace.ConstantBaseChange.can r A ≫ (FiniteFields.Etale.smallEtalePushforward r).map (WeilConjectures.CurveTrace.ConstantBaseChange.can p A) ≫ (FiniteFields.Etale.smallEtalePushforwardComp p r).hom.app (WeilConjectures.Etale.const A' A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can (p ≫ r) A := by
  have u := WeilConjectures.Etale.unit_pullbackComp p r (WeilConjectures.Etale.const C' A)
  have n1 := (adj p).unit.naturality (WeilConjectures.Etale.constIso r A).hom
  have n2 := (FiniteFields.Etale.smallEtalePushforwardComp p r).hom.naturality
    ((FiniteFields.Etale.smallEtalePullback p).map (WeilConjectures.Etale.constIso r A).hom ≫ (WeilConjectures.Etale.constIso p A).hom)
  have hc := WeilConjectures.CurveTrace.ConstantBaseChange.constIso_comp_hom p r A
  have key : (FiniteFields.Etale.smallEtalePullbackComp p r).hom.app (WeilConjectures.Etale.const C' A) ≫ (FiniteFields.Etale.smallEtalePullback p).map (WeilConjectures.Etale.constIso r A).hom ≫
      (WeilConjectures.Etale.constIso p A).hom = (WeilConjectures.Etale.constIso (p ≫ r) A).hom := by
    rw [hc, Iso.hom_inv_id_app_assoc]
  have keyF := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward (p ≫ r)).map z) key
  have n1r := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward r).map z) n1
  simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, Functor.comp_map, Functor.id_map, CategoryTheory.Functor.map_comp, Category.assoc] at u n1r n2 keyF ⊢
  rw [reassoc_of% n1r, n2, reassoc_of% u, keyF]


theorem _root_.WeilConjectures.CurveTrace.ConstantBaseChange.can_congr {X Y : Scheme.{0}} {f f' : Y ⟶ X} (e : f = f') (A : Ab.{1}) :
    WeilConjectures.CurveTrace.ConstantBaseChange.can f A ≫ (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward e)).app (WeilConjectures.Etale.const Y A) = WeilConjectures.CurveTrace.ConstantBaseChange.can f' A := by
  subst e
  simp

end WeilConjectures.CurveTrace.ConstantBaseChange

namespace WeilConjectures.CurveTrace.GaloisPush

open WeilConjectures.CurveTrace.ConstantBaseChange

set_option backward.isDefEq.respectTransparency.types false

section Unit

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

end Unit


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.bcTheta_congr {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g₀ g : X' ⟶ X} {g' g'' : Y' ⟶ Y}
    (h : IsPullback g' f' f g) (h' : IsPullback g'' f' f g₀) (e₁ : g' = g'') (e₂ : g = g₀)
    (H : FiniteFields.Etale.SmallEtaleAbelianSheaf Y') :
    (WeilConjectures.Etale.bcTheta h).app H = (FiniteFields.Etale.smallEtalePushforward f).map ((eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward e₁)).app H) ≫
      (WeilConjectures.Etale.bcTheta h').app H ≫ (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward e₂.symm)).app ((FiniteFields.Etale.smallEtalePushforward f').obj H) := by
  subst e₁ e₂
  simp

variable {T Q U O : Scheme.{0}} {a : T ⟶ Q} {d : T ⟶ T} {e : Q ⟶ Q} {p : Q ⟶ U} {s : T ⟶ O} {o : O ⟶ U}


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.cube_site_gen (hD : IsPullback e p p (𝟙 U)) (hB : IsPullback a s p o) (hT : IsPullback d s s (𝟙 O))
    (he : d ≫ a = a ≫ e) (K : FiniteFields.Etale.SmallEtaleAbelianSheaf T) :
    (FiniteFields.Etale.smallEtalePushforward p).map ((FiniteFields.Etale.smallEtalePushforwardComp a e).inv.app K) ≫
        (WeilConjectures.Etale.bcTheta hD).app ((FiniteFields.Etale.smallEtalePushforward a).obj K) ≫
        (FiniteFields.Etale.smallEtalePushforwardId U).hom.app ((FiniteFields.Etale.smallEtalePushforward p).obj ((FiniteFields.Etale.smallEtalePushforward a).obj K)) ≫
        (WeilConjectures.Etale.bcTheta hB).app K =
      (FiniteFields.Etale.smallEtalePushforward p).map ((eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward he.symm)).app K ≫
          (FiniteFields.Etale.smallEtalePushforwardComp d a).inv.app K) ≫
        (WeilConjectures.Etale.bcTheta hB).app ((FiniteFields.Etale.smallEtalePushforward d).obj K) ≫
        (FiniteFields.Etale.smallEtalePushforward o).map ((WeilConjectures.Etale.bcTheta hT).app K) ≫
        (FiniteFields.Etale.smallEtalePushforward o).map ((FiniteFields.Etale.smallEtalePushforwardId O).hom.app
          ((FiniteFields.Etale.smallEtalePushforward s).obj K)) := by
  have P1 := WeilConjectures.Etale.bcTheta_paste hD hB K
  have P2 := WeilConjectures.Etale.bcTheta_paste hB hT K
  have C := WeilConjectures.CurveTrace.GaloisPush.bcTheta_congr (hB.paste_horiz hD) (hT.paste_horiz hB) he.symm
    ((Category.comp_id o).trans (Category.id_comp o).symm) K
  have nI := (FiniteFields.Etale.smallEtalePushforwardId U).hom.naturality ((WeilConjectures.Etale.bcTheta hB).app K)
  have uR := WeilConjectures.CurveTrace.GaloisPush.pushComp_id_right o ((FiniteFields.Etale.smallEtalePushforward s).obj K)
  have uL := WeilConjectures.CurveTrace.GaloisPush.pushComp_id_left o ((FiniteFields.Etale.smallEtalePushforward s).obj K)
  simp only [Functor.id_map] at nI
  refine Eq.trans (b := (WeilConjectures.Etale.bcTheta (hB.paste_horiz hD)).app K ≫
    (eqToHom (congrArg FiniteFields.Etale.smallEtalePushforward (Category.comp_id o))).app ((FiniteFields.Etale.smallEtalePushforward s).obj K)) ?_ ?_
  · rw [P1, ← uR]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    erw [nI]
    rfl
  · rw [C, P2]
    simp only [Category.assoc, CategoryTheory.Functor.map_comp]
    rw [← NatTrans.comp_app, eqToHom_trans]
    erw [← uL]
    simp only [Iso.hom_inv_id_app_assoc]


def _root_.WeilConjectures.CurveTrace.GaloisPush.lamSq {Y X : Scheme.{0}} {e : Y ⟶ Y} {p : Y ⟶ X} (h : IsPullback e p p (𝟙 X)) (A : Ab.{1}) :
    (FiniteFields.Etale.smallEtalePushforward p).obj (WeilConjectures.Etale.const Y A) ⟶ (FiniteFields.Etale.smallEtalePushforward p).obj (WeilConjectures.Etale.const Y A) :=
  (FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can e A) ≫ (WeilConjectures.Etale.bcTheta h).app (WeilConjectures.Etale.const Y A) ≫
    (FiniteFields.Etale.smallEtalePushforwardId X).hom.app ((FiniteFields.Etale.smallEtalePushforward p).obj (WeilConjectures.Etale.const Y A))


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.lam_theta_gen (hD : IsPullback e p p (𝟙 U)) (hB : IsPullback a s p o) (hT : IsPullback d s s (𝟙 O))
    (he : d ≫ a = a ≫ e) (A : Ab.{1}) :
    WeilConjectures.CurveTrace.GaloisPush.lamSq hD A ≫ (FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A) ≫ (WeilConjectures.Etale.bcTheta hB).app (WeilConjectures.Etale.const T A) =
      (FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A) ≫ (WeilConjectures.Etale.bcTheta hB).app (WeilConjectures.Etale.const T A) ≫
        (FiniteFields.Etale.smallEtalePushforward o).map (WeilConjectures.CurveTrace.GaloisPush.lamSq hT A) := by
  have nI : (FiniteFields.Etale.smallEtalePushforwardId U).hom.app ((FiniteFields.Etale.smallEtalePushforward p).obj (WeilConjectures.Etale.const Q A)) ≫
      (FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A) =
      (FiniteFields.Etale.smallEtalePushforward (𝟙 U)).map ((FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A)) ≫
        (FiniteFields.Etale.smallEtalePushforwardId U).hom.app ((FiniteFields.Etale.smallEtalePushforward p).obj
          ((FiniteFields.Etale.smallEtalePushforward a).obj (WeilConjectures.Etale.const T A))) :=
    ((FiniteFields.Etale.smallEtalePushforwardId U).hom.naturality ((FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A))).symm
  have nθU : (WeilConjectures.Etale.bcTheta hD).app (WeilConjectures.Etale.const Q A) ≫
      (FiniteFields.Etale.smallEtalePushforward (𝟙 U)).map ((FiniteFields.Etale.smallEtalePushforward p).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A)) =
      (FiniteFields.Etale.smallEtalePushforward p).map ((FiniteFields.Etale.smallEtalePushforward e).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A)) ≫
        (WeilConjectures.Etale.bcTheta hD).app ((FiniteFields.Etale.smallEtalePushforward a).obj (WeilConjectures.Etale.const T A)) :=
    ((WeilConjectures.Etale.bcTheta hD).naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can a A)).symm
  have c1 := WeilConjectures.CurveTrace.ConstantBaseChange.can_comp a e A
  have c1' : WeilConjectures.CurveTrace.ConstantBaseChange.can e A ≫ (FiniteFields.Etale.smallEtalePushforward e).map (WeilConjectures.CurveTrace.ConstantBaseChange.can a A) =
      WeilConjectures.CurveTrace.ConstantBaseChange.can (a ≫ e) A ≫ (FiniteFields.Etale.smallEtalePushforwardComp a e).inv.app (WeilConjectures.Etale.const T A) := by
    rw [← c1]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have c1F := congrArg (fun z => (FiniteFields.Etale.smallEtalePushforward p).map z) c1'
  have hS := WeilConjectures.CurveTrace.GaloisPush.cube_site_gen hD hB hT he (WeilConjectures.Etale.const T A)
  have nθB := (WeilConjectures.Etale.bcTheta hB).naturality (WeilConjectures.CurveTrace.ConstantBaseChange.can d A)
  have c2 := WeilConjectures.CurveTrace.ConstantBaseChange.can_comp d a A
  have cg := WeilConjectures.CurveTrace.ConstantBaseChange.can_congr he.symm A
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at c1F hS
  simp only [Functor.comp_map] at nθB
  simp only [WeilConjectures.CurveTrace.GaloisPush.lamSq, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% nI, reassoc_of% nθU, reassoc_of% c1F, hS, ← reassoc_of% nθB]
  rw [← CategoryTheory.Functor.map_comp_assoc, cg, ← c2]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (FiniteFields.Etale.smallEtalePushforward p)
    ((FiniteFields.Etale.smallEtalePushforwardComp d a).hom.app _), Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]


theorem _root_.WeilConjectures.CurveTrace.GaloisPush.deck_baseChange_gen [IsFinite p] (hD : IsPullback e p p (𝟙 U)) (hB : IsPullback a s p o)
    (hT : IsPullback d s s (𝟙 O)) (he : d ≫ a = a ≫ e) (A : Ab.{1}) :
    (FiniteFields.Etale.smallEtalePushforward s).map (WeilConjectures.Etale.constIso a A).inv ≫ ((WeilConjectures.Etale.bcIso hB).app (WeilConjectures.Etale.const Q A)).inv ≫
        (FiniteFields.Etale.smallEtalePullback o).map (WeilConjectures.CurveTrace.GaloisPush.lamSq hD A) ≫ (WeilConjectures.Etale.bcMap hB).app (WeilConjectures.Etale.const Q A) ≫
        (FiniteFields.Etale.smallEtalePushforward s).map (WeilConjectures.Etale.constIso a A).hom =
      WeilConjectures.CurveTrace.GaloisPush.lamSq hT A := by
  have key : (FiniteFields.Etale.smallEtalePullback o).map (WeilConjectures.CurveTrace.GaloisPush.lamSq hD A) ≫ (WeilConjectures.Etale.bcMap hB).app (WeilConjectures.Etale.const Q A) ≫
      (FiniteFields.Etale.smallEtalePushforward s).map (WeilConjectures.Etale.constIso a A).hom =
      (WeilConjectures.Etale.bcMap hB).app (WeilConjectures.Etale.const Q A) ≫ (FiniteFields.Etale.smallEtalePushforward s).map (WeilConjectures.Etale.constIso a A).hom ≫ WeilConjectures.CurveTrace.GaloisPush.lamSq hT A := by
    apply ((FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction o).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have t := WeilConjectures.Etale.bcMap_transpose hB (WeilConjectures.Etale.const Q A)
    have u := (FiniteFields.Etale.smallEtalePullbackPushforwardAdjunction o).unit.naturality (WeilConjectures.CurveTrace.GaloisPush.lamSq hD A)
    have nθ := (WeilConjectures.Etale.bcTheta hB).naturality (WeilConjectures.Etale.constIso a A).hom
    have L := WeilConjectures.CurveTrace.GaloisPush.lam_theta_gen hD hB hT he A
    simp only [Functor.comp_map, Functor.id_map] at u nθ
    simp only [WeilConjectures.CurveTrace.ConstantBaseChange.can, CategoryTheory.Functor.map_comp, Category.assoc] at L
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← reassoc_of% u, ← reassoc_of% t, ← reassoc_of% t, ← nθ, ← reassoc_of% nθ, L]
  have hi : ((WeilConjectures.Etale.bcIso hB).app (WeilConjectures.Etale.const Q A)).inv ≫ (WeilConjectures.Etale.bcMap hB).app (WeilConjectures.Etale.const Q A) = 𝟙 _ :=
    ((WeilConjectures.Etale.bcIso hB).app (WeilConjectures.Etale.const Q A)).inv_hom_id
  rw [key, reassoc_of% hi, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.CurveTrace.GaloisPush

end


