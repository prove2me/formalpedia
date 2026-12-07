-- Prove2me | Definitions.hex_56.hex_57.Def_WeilConjectures_CurveTrace_PerfectRegularCoefficientFunctor
-- name    : WeilConjectures_CurveTrace_PerfectRegularCoefficientFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:48.237646+00:00
-- url     : https://prove2.me/theorems/5657b577-fe71-514f-bcff-eddae4142514
-- title:
--   The regular sheaf of an étale cover and its extension by zero, as functors of the coefficient group, with deck transformations
-- statement:
--   Let $X$ be a scheme. Abelian groups are in universe $1$ and sheaves are abelian sheaves on small étale sites.
--
--   - `locallyConstantCoefficientFunctor`: the functor sending an abelian group $A$ to the sheaf of locally constant $A$-valued functions on $X$.
--   - `constantLocallyConstantCoefficientIso`: a natural isomorphism between the constant sheaf functor and this functor.
--   - `locallyConstantCoefficientFunctor_preservesFiniteColimits`, `locallyConstantCoefficientFunctor_additive`: this functor preserves finite colimits and is additive. Registered as instances.
--   - `GaloisPush.coefficientFunctor`: for an étale $X$-scheme $\pi\colon P\to X$, the functor $A\mapsto\pi_*(\text{locally constant }A\text{-valued functions on }P)$, the regular sheaf of $P$ with coefficients $A$.
--   - `GaloisPush.coefficientFunctor_preservesFiniteColimits`: it preserves finite colimits when $\pi$ is finite. Registered as an instance.
--   - `GaloisPush.deckCoefficientTransformation`: for an automorphism $g$ of $P$ over $X$, the natural endomorphism of this functor given by the action of $g$ on the regular sheaf.
--   - `FrameShriek.coefficientFunctor`: for an open $U\subset X$ and a finite frame cover $R$ over $U$ with total space $P\to U$, the functor $A\mapsto j_!$ of the regular sheaf of $P$ with coefficients $A$, where $j\colon U\to X$.
--   - `FrameShriek.coefficientFunctor_preservesFiniteColimits`, `FrameShriek.coefficientFunctor_additive`: it preserves finite colimits and is additive. Registered as instances.
--   - `FrameShriek.deckCoefficientTransformation`: for $g\in\operatorname{Aut}(M)$, the natural endomorphism of this functor induced by the deck transformation of $g$.
--
--   **Formalization Note.** Schemes are in universe $0$. Automorphisms of $P$ act through the opposite group `(Aut P)ᵐᵒᵖ`. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite M]` is not a hypothesis of `coefficientFunctor`, `coefficientFunctor_preservesFiniteColimits`, `coefficientFunctor_additive`, `deckCoefficientTransformation`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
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
import Mathlib.CategoryTheory.Adjunction.CompositionIso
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
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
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
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_61.hex_85.Def_WeilConjectures_CurveTrace_PerfectFrameCompactComplex
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

def _root_.WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor (X : Scheme.{0}) : Ab.{1} ⥤ FiniteFields.Etale.SmallEtaleAbelianSheaf X where
  obj A := WeilConjectures.Etale.LocConstU.LC (X := X) A
  map a := WeilConjectures.Etale.LocConstU.LCmap a
  map_id A := by apply Sheaf.hom_ext; ext V s x; rfl
  map_comp a b := by apply Sheaf.hom_ext; ext V s x; rfl

def _root_.WeilConjectures.CurveTrace.constantLocallyConstantCoefficientIso (X : Scheme.{0}) :
    constantSheaf (FiniteFields.Etale.smallEtaleSiteTopology X) Ab.{1} ≅ WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor X :=
  NatIso.ofComponents (fun A => WeilConjectures.Etale.LocConstU.constIsoLC A) (by
    intro A B a
    exact WeilConjectures.Etale.LocConstU.constMap_phiLC a)

instance _root_.WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor_preservesFiniteColimits (X : Scheme.{0}) :
    PreservesFiniteColimits (WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor X) :=
  preservesFiniteColimits_of_natIso (WeilConjectures.CurveTrace.constantLocallyConstantCoefficientIso X)

instance _root_.WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor_additive (X : Scheme.{0}) :
    (WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor X).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

namespace GaloisPush

variable {X : Scheme.{0}} (P : X.Etale)

def _root_.WeilConjectures.CurveTrace.GaloisPush.coefficientFunctor : Ab.{1} ⥤ FiniteFields.Etale.SmallEtaleAbelianSheaf X :=
  WeilConjectures.CurveTrace.locallyConstantCoefficientFunctor P.left ⋙ FiniteFields.Etale.smallEtalePushforward P.hom

instance _root_.WeilConjectures.CurveTrace.GaloisPush.coefficientFunctor_preservesFiniteColimits [IsFinite P.hom] :
    PreservesFiniteColimits (WeilConjectures.CurveTrace.GaloisPush.coefficientFunctor P) :=
  comp_preservesFiniteColimits _ _

def _root_.WeilConjectures.CurveTrace.GaloisPush.deckCoefficientTransformation (g : (Aut P)ᵐᵒᵖ) : WeilConjectures.CurveTrace.GaloisPush.coefficientFunctor P ⟶ WeilConjectures.CurveTrace.GaloisPush.coefficientFunctor P where
  app A := WeilConjectures.CurveTrace.GaloisPush.action P A g
  naturality A B a := by
    apply Sheaf.hom_ext
    ext V s x
    rfl

end GaloisPush

namespace FrameShriek

variable {X : Scheme.{0}} (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)

def _root_.WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor : Ab.{1} ⥤ FiniteFields.Etale.SmallEtaleAbelianSheaf X :=
  WeilConjectures.CurveTrace.GaloisPush.coefficientFunctor R.P ⋙ WeilConjectures.Etale.shriek U.ι

instance _root_.WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor_preservesFiniteColimits : PreservesFiniteColimits (WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor U R) := by
  haveI : IsFinite R.P.hom := R.finite_projection
  exact comp_preservesFiniteColimits _ _

instance _root_.WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor_additive : (WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor U R).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

def _root_.WeilConjectures.CurveTrace.FrameShriek.deckCoefficientTransformation (g : WeilConjectures.CurveTrace.FrameCover.Group M) :
    WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor U R ⟶ WeilConjectures.CurveTrace.FrameShriek.coefficientFunctor U R :=
  Functor.whiskerRight
    (WeilConjectures.CurveTrace.GaloisPush.deckCoefficientTransformation R.P ((WeilConjectures.CurveTrace.FrameCover.deckGroupHom R.toRelRepr) g))
    (WeilConjectures.Etale.shriek U.ι)

end FrameShriek

end WeilConjectures.CurveTrace

end


