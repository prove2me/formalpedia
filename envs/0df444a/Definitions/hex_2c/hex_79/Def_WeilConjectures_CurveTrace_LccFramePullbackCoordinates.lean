-- Prove2me | Definitions.hex_2c.hex_79.Def_WeilConjectures_CurveTrace_LccFramePullbackCoordinates
-- name    : WeilConjectures_CurveTrace_LccFramePullbackCoordinates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:07:35.068749+00:00
-- url     : https://prove2.me/theorems/2c7920c0-8099-52dd-b145-82954da9bed6
-- title:
--   Coordinates of sections of a sheaf with a frame after pullback to the frame cover
-- statement:
--   Let $X$ be a scheme, $L$ an abelian sheaf on its small étale site, $M$ an abelian group, $U$ an étale $X$-scheme and $R$ a relative frame representation of $L$ with values in $M$ over $U$, with étale $P\to X$ and frame $z\colon M\to L(P)$.
--
--   - `FrameCover.pullObject`: for an étale $X$-scheme $V$, the fibre product $V\times_XP$, as an étale $X$-scheme (an abbreviation).
--   - `FrameCover.pullToFrame`, `FrameCover.pullToBase`: its projections to $P$ and to $V$.
--   - `FrameCover.pullMap`: the morphism $V\times_XP\to W\times_XP$ induced by $f\colon V\to W$; `pullMap_frame` and `pullMap_base` state its compatibility with the two projections.
--   - `FrameCover.pulledCoordinates`: the additive map from $L(V)$ to locally constant functions $V\times_XP\to M$, sending a section to the coordinates of its restriction to $V\times_XP$ in the frame pulled back along the projection to $P$.
--   - `FrameCover.pulledCoordinates_natural`: for $f\colon V\to W$ and $s\in L(W)$, the pulled coordinates of $s|_V$ are the pullback along `pullMap f` of the pulled coordinates of $s$.
--
--   **Formalization Note.** Schemes are in universe $0$ and $M$ in `Type`. A local instance records that $P\to X$ is étale. The file also declares the local instance `frame_etale`, not named above.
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
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.FrameCover

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] {U : X.Etale} (R : WeilConjectures.TraceFormula.Finiteness.RelRepr L M U)

local instance _root_.WeilConjectures.CurveTrace.FrameCover.frame_etale : AlgebraicGeometry.Etale R.P.hom := R.P.prop

abbrev _root_.WeilConjectures.CurveTrace.FrameCover.pullObject (V : X.Etale) : X.Etale :=
  (WeilConjectures.Etale.etaleMap R.P.hom).obj ((FiniteFields.Etale.smallEtaleBaseChange R.P.hom).obj V)

def _root_.WeilConjectures.CurveTrace.FrameCover.pullToFrame (V : X.Etale) : WeilConjectures.CurveTrace.FrameCover.pullObject R V ⟶ R.P :=
  MorphismProperty.Over.homMk (pullback.snd V.hom R.P.hom) rfl trivial

def _root_.WeilConjectures.CurveTrace.FrameCover.pullToBase (V : X.Etale) : WeilConjectures.CurveTrace.FrameCover.pullObject R V ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom R.P.hom) pullback.condition trivial

def _root_.WeilConjectures.CurveTrace.FrameCover.pullMap {V W : X.Etale} (f : V ⟶ W) : WeilConjectures.CurveTrace.FrameCover.pullObject R V ⟶ WeilConjectures.CurveTrace.FrameCover.pullObject R W :=
  (WeilConjectures.Etale.etaleMap R.P.hom).map ((FiniteFields.Etale.smallEtaleBaseChange R.P.hom).map f)

@[reassoc] theorem _root_.WeilConjectures.CurveTrace.FrameCover.pullMap_frame {V W : X.Etale} (f : V ⟶ W) :
    WeilConjectures.CurveTrace.FrameCover.pullMap R f ≫ WeilConjectures.CurveTrace.FrameCover.pullToFrame R W = WeilConjectures.CurveTrace.FrameCover.pullToFrame R V := by
  apply MorphismProperty.Over.Hom.ext
  exact MorphismProperty.Over.w ((FiniteFields.Etale.smallEtaleBaseChange R.P.hom).map f)

@[reassoc] theorem _root_.WeilConjectures.CurveTrace.FrameCover.pullMap_base {V W : X.Etale} (f : V ⟶ W) :
    WeilConjectures.CurveTrace.FrameCover.pullMap R f ≫ WeilConjectures.CurveTrace.FrameCover.pullToBase R W = WeilConjectures.CurveTrace.FrameCover.pullToBase R V ≫ f := by
  apply MorphismProperty.Over.Hom.ext
  change ((FiniteFields.Etale.smallEtaleBaseChange R.P.hom).map f).left ≫ pullback.fst W.hom R.P.hom =
    pullback.fst V.hom R.P.hom ≫ f.left
  change pullback.map V.hom R.P.hom W.hom R.P.hom f.left (𝟙 _) (𝟙 _)
    (by simp [MorphismProperty.Over.w]) (by simp) ≫ pullback.fst W.hom R.P.hom = _
  simp

def _root_.WeilConjectures.CurveTrace.FrameCover.pulledCoordinates (V : X.Etale) : WeilConjectures.TraceFormula.Finiteness.Γs L V →+ LocallyConstant (WeilConjectures.CurveTrace.FrameCover.pullObject R V).left M :=
  (WeilConjectures.CurveTrace.FrameCover.coordinates R (WeilConjectures.CurveTrace.FrameCover.pullObject R V) (WeilConjectures.CurveTrace.FrameCover.pullToFrame R V)).toAddMonoidHom.comp
    (L.obj.map (WeilConjectures.CurveTrace.FrameCover.pullToBase R V).op).hom

theorem _root_.WeilConjectures.CurveTrace.FrameCover.pulledCoordinates_natural {V W : X.Etale} (f : V ⟶ W) (s : WeilConjectures.TraceFormula.Finiteness.Γs L W) :
    WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R V (L.obj.map f.op s) =
      WeilConjectures.TraceFormula.Finiteness.lcComap (WeilConjectures.CurveTrace.FrameCover.pullMap R f) (WeilConjectures.CurveTrace.FrameCover.pulledCoordinates R W s) := by
  change WeilConjectures.CurveTrace.FrameCover.coordinates R (WeilConjectures.CurveTrace.FrameCover.pullObject R V) (WeilConjectures.CurveTrace.FrameCover.pullToFrame R V)
      (L.obj.map (WeilConjectures.CurveTrace.FrameCover.pullToBase R V).op (L.obj.map f.op s)) =
    WeilConjectures.TraceFormula.Finiteness.lcComap (WeilConjectures.CurveTrace.FrameCover.pullMap R f) (WeilConjectures.CurveTrace.FrameCover.coordinates R (WeilConjectures.CurveTrace.FrameCover.pullObject R W) (WeilConjectures.CurveTrace.FrameCover.pullToFrame R W)
      (L.obj.map (WeilConjectures.CurveTrace.FrameCover.pullToBase R W).op s))
  rw [← WeilConjectures.CurveTrace.FrameCover.coordinates_natural, WeilConjectures.CurveTrace.FrameCover.pullMap_frame]
  simp only [WeilConjectures.TraceFormula.Finiteness.map_map]
  rw [WeilConjectures.CurveTrace.FrameCover.pullMap_base]

end WeilConjectures.CurveTrace.FrameCover

end


