-- Prove2me | Definitions.hex_4c.hex_5e.Def_WeilConjectures_CurveTrace_LccFrameRegularMap
-- name    : WeilConjectures_CurveTrace_LccFrameRegularMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:32.486524+00:00
-- url     : https://prove2.me/theorems/4c5efbfb-b496-5baf-bc48-2c55a3dbaaef
-- title:
--   The map from a sheaf with a frame to the regular sheaf of its frame cover attached to an additive map of coefficients, and its behaviour under deck transformations
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ an abelian group, $U$ an étale $X$-scheme and $R$ a relative frame representation of $L$ with values in $M$ over $U$, with étale $P\to X$. For an abelian group $A$, the regular sheaf of $P$ with coefficients $A$ sends $V$ to the locally constant functions $V\times_XP\to A$.
--
--   - `FrameCover.regularMap`: for an additive map $\ell\colon M\to A$, the morphism of sheaves from $L$ to the regular sheaf sending a section over $V$ to $\ell$ composed with its coordinates pulled back to $V\times_XP$.
--   - `FrameCover.regularMap_zero`, `FrameCover.regularMap_add`: it is additive in $\ell$.
--   - `FrameCover.pullDeck`: for an additive automorphism $e$ of $M$, the automorphism of $V\times_XP$ induced by the deck transformation of $e$; `pullDeck_frame`, `pullDeck_base` state that it lies over the deck transformation of $P$ and over the identity of $V$.
--   - `FrameCover.pulledCoordinates_deck`: pulling the pulled coordinates of a section back along `pullDeck e` composes them with $e^{-1}$.
--   - `FrameCover.regularMap_deck`: `regularMap ℓ` followed by the action of the deck transformation of $e$ on the regular sheaf equals `regularMap` of $\ell\circ e^{-1}$.
--
--   **Formalization Note.** Schemes are in universe $0$, $M$ in `Type`, $A$ in universe $1$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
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
import Mathlib.Algebra.Module.ZMod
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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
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
import Definitions.hex_ec.hex_c1.Def_WeilConjectures_CurveTrace_LccFrameCoordinates
import Definitions.hex_2c.hex_79.Def_WeilConjectures_CurveTrace_LccFramePullbackCoordinates
import Definitions.hex_56.hex_d4.Def_WeilConjectures_CurveTrace_LccGaloisAction
import Definitions.hex_29.hex_04.Def_WeilConjectures_CurveTrace_PerfectGaloisPushAction
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] {U : X.Etale} (R : WeilConjectures.TraceFormula.Finiteness.RelRepr L M U)
  (A : Ab.{1})

def _root_.WeilConjectures.CurveTrace.FrameCover.regularMap (ℓ : M →+ A) : L ⟶ WeilConjectures.CurveTrace.GaloisPush.regularSheaf R.P A :=
  ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        ((LocallyConstant.mapAddMonoidHom ℓ).comp (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop))
      naturality V W f := by
        ext s
        change (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R W.unop (L.obj.map f s)).map ℓ =
          WeilConjectures.TraceFormula.Finiteness.lcComap (WeilConjectures.CurveTrace.FrameCover.pullMap R f.unop) ((WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map ℓ)
        exact congrArg (fun c : LocallyConstant (WeilConjectures.CurveTrace.FrameCover.pullObject R W.unop).left M => c.map ℓ)
          (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates_natural R f.unop s) }

@[simp] theorem _root_.WeilConjectures.CurveTrace.FrameCover.regularMap_zero : WeilConjectures.CurveTrace.FrameCover.regularMap R A 0 = 0 := by
  apply Sheaf.hom_ext
  ext V s
  change ((WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map (0 : M →+ A)) = 0
  apply LocallyConstant.ext
  intro x
  rfl

theorem _root_.WeilConjectures.CurveTrace.FrameCover.regularMap_add (ℓ k : M →+ A) :
    WeilConjectures.CurveTrace.FrameCover.regularMap R A (ℓ + k) = WeilConjectures.CurveTrace.FrameCover.regularMap R A ℓ + WeilConjectures.CurveTrace.FrameCover.regularMap R A k := by
  apply Sheaf.hom_ext
  ext V s
  change ((WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map (ℓ + k)) =
    (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map ℓ + (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map k
  apply LocallyConstant.ext
  intro x
  rfl

def _root_.WeilConjectures.CurveTrace.FrameCover.pullDeck (e : M ≃+ M) (V : X.Etale) : WeilConjectures.CurveTrace.FrameCover.pullObject R V ⟶ WeilConjectures.CurveTrace.FrameCover.pullObject R V :=
  MorphismProperty.Over.homMk (WeilConjectures.CurveTrace.GaloisPush.deckBaseChange R.P (WeilConjectures.CurveTrace.FrameCover.deckIso R e) V)
    (by simp [WeilConjectures.CurveTrace.FrameCover.pullObject, WeilConjectures.CurveTrace.GaloisPush.deckBaseChange, Category.assoc]) trivial

@[reassoc] theorem _root_.WeilConjectures.CurveTrace.FrameCover.pullDeck_frame (e : M ≃+ M) (V : X.Etale) :
    WeilConjectures.CurveTrace.FrameCover.pullDeck R e V ≫ WeilConjectures.CurveTrace.FrameCover.pullToFrame R V = WeilConjectures.CurveTrace.FrameCover.pullToFrame R V ≫ WeilConjectures.CurveTrace.FrameCover.deck R e := by
  apply MorphismProperty.Over.Hom.ext
  exact WeilConjectures.CurveTrace.GaloisPush.deckBaseChange_snd R.P (WeilConjectures.CurveTrace.FrameCover.deckIso R e) V

@[reassoc] theorem _root_.WeilConjectures.CurveTrace.FrameCover.pullDeck_base (e : M ≃+ M) (V : X.Etale) :
    WeilConjectures.CurveTrace.FrameCover.pullDeck R e V ≫ WeilConjectures.CurveTrace.FrameCover.pullToBase R V = WeilConjectures.CurveTrace.FrameCover.pullToBase R V := by
  apply MorphismProperty.Over.Hom.ext
  exact WeilConjectures.CurveTrace.GaloisPush.deckBaseChange_fst R.P (WeilConjectures.CurveTrace.FrameCover.deckIso R e) V

theorem _root_.WeilConjectures.CurveTrace.FrameCover.pulledCoordinates_deck (e : M ≃+ M) (V : X.Etale) (s : WeilConjectures.TraceFormula.Finiteness.Γs L V) :
    WeilConjectures.TraceFormula.Finiteness.lcComap (WeilConjectures.CurveTrace.FrameCover.pullDeck R e V) (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V s) =
      (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V s).map e.symm := by
  change WeilConjectures.TraceFormula.Finiteness.lcComap (WeilConjectures.CurveTrace.FrameCover.pullDeck R e V)
      (WeilConjectures.CurveTrace.FrameCover.coordinates R (WeilConjectures.CurveTrace.FrameCover.pullObject R V) (WeilConjectures.CurveTrace.FrameCover.pullToFrame R V)
        (L.obj.map (WeilConjectures.CurveTrace.FrameCover.pullToBase R V).op s)) = _
  rw [← WeilConjectures.CurveTrace.FrameCover.coordinates_natural, WeilConjectures.CurveTrace.FrameCover.pullDeck_frame, WeilConjectures.CurveTrace.FrameCover.coordinates_deck]
  congr 1
  rw [WeilConjectures.TraceFormula.Finiteness.map_map, WeilConjectures.CurveTrace.FrameCover.pullDeck_base]
  rfl

theorem _root_.WeilConjectures.CurveTrace.FrameCover.regularMap_deck (ℓ : M →+ A) (e : M ≃+ M) :
    WeilConjectures.CurveTrace.FrameCover.regularMap R A ℓ ≫ WeilConjectures.CurveTrace.GaloisPush.action R.P A (MulOpposite.op (WeilConjectures.CurveTrace.FrameCover.deckIso R e)) =
      WeilConjectures.CurveTrace.FrameCover.regularMap R A (ℓ.comp e.symm.toAddMonoidHom) := by
  apply Sheaf.hom_ext
  ext V s
  change (LocallyConstant.comap _ ((WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map ℓ)) =
    (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s).map (ℓ.comp e.symm.toAddMonoidHom)
  apply LocallyConstant.ext
  intro x
  change ℓ (WeilConjectures.TraceFormula.Finiteness.lcComap (WeilConjectures.CurveTrace.FrameCover.pullDeck R e V.unop) (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s) x) =
    ℓ (e.symm (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V.unop s x))
  rw [WeilConjectures.CurveTrace.FrameCover.pulledCoordinates_deck]
  rfl

end WeilConjectures.CurveTrace.FrameCover

end


