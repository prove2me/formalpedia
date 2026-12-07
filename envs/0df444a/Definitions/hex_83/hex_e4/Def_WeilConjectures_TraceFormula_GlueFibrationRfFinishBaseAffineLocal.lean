-- Prove2me | Definitions.hex_83.hex_e4.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseAffineLocal
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseAffineLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:03.981481+00:00
-- url     : https://prove2.me/theorems/83e47935-ccbe-569b-89cd-9488ca25e85a
-- title:
--   Base change of a cartesian square to an affine scheme over the base is cartesian
-- statement:
--   Consider a cartesian square of schemes with $f\colon Y\to X$, $g\colon X'\to X$, $f'\colon Y'\to X'$, $g'\colon Y'\to Y$, and a morphism $u\colon\operatorname{Spec}R\to X$. Write $u'\colon X'\times_X\operatorname{Spec}R\to X'$ for the projection.
--
--   - `finishBase_affineSourceMap`: the morphism $Y'\times_{X'}(X'\times_X\operatorname{Spec}R)\to Y\times_X\operatorname{Spec}R$ induced by $g'$ and by the projection to $\operatorname{Spec}R$.
--   - `finishBase_affineSourceMap_fst`, `finishBase_affineSourceMap_snd`: its composites with the two projections of $Y\times_X\operatorname{Spec}R$.
--   - `finishBase_affineSquare`: the square formed by this morphism, the projection $Y'\times_{X'}(X'\times_X\operatorname{Spec}R)\to X'\times_X\operatorname{Spec}R$, and the projections $Y\times_X\operatorname{Spec}R\to\operatorname{Spec}R$, $X'\times_X\operatorname{Spec}R\to\operatorname{Spec}R$ is cartesian. All declarations are in the namespace `TraceFormula.Glue`.
--
--   **Formalization Note.** Schemes are in universe $0$; fibre products are Mathlib's chosen pullbacks. Affineness of the source of $u$ plays no role in these statements.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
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
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian





namespace WeilConjectures.TraceFormula.Glue

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
  {R : CommRingCat} (u : Spec R ⟶ X)


def _root_.WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap :
    pullback f' (pullback.fst g u) ⟶ pullback f u := by
  let u' := pullback.fst g u
  let gU := pullback.snd g u
  have hcond : u' ≫ g = gU ≫ u := pullback.condition
  have hbig : IsPullback (pullback.fst f' u' ≫ g') (pullback.snd f' u') f (u' ≫ g) :=
    (IsPullback.of_hasPullback f' u').paste_horiz h
  exact pullback.lift (pullback.fst f' u' ≫ g') (pullback.snd f' u' ≫ gU) (by
    rw [hbig.w, hcond, Category.assoc])

theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap_fst :
    WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap h u ≫ pullback.fst f u =
      pullback.fst f' (pullback.fst g u) ≫ g' := by
  exact pullback.lift_fst _ _ _

theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap_snd :
    WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap h u ≫ pullback.snd f u =
      pullback.snd f' (pullback.fst g u) ≫ pullback.snd g u := by
  exact pullback.lift_snd _ _ _


theorem _root_.WeilConjectures.TraceFormula.Glue.finishBase_affineSquare :
    IsPullback (WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap h u)
      (pullback.snd f' (pullback.fst g u)) (pullback.snd f u) (pullback.snd g u) := by
  have hcond : pullback.fst g u ≫ g = pullback.snd g u ≫ u := pullback.condition
  have hbig : IsPullback (pullback.fst f' (pullback.fst g u) ≫ g')
      (pullback.snd f' (pullback.fst g u)) f (pullback.fst g u ≫ g) :=
    (IsPullback.of_hasPullback f' (pullback.fst g u)).paste_horiz h
  have hbig2 : IsPullback (WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap h u ≫ pullback.fst f u)
      (pullback.snd f' (pullback.fst g u)) f (pullback.snd g u ≫ u) := by
    rw [WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap_fst, ← hcond]
    exact hbig
  exact IsPullback.of_right hbig2 (WeilConjectures.TraceFormula.Glue.finishBase_affineSourceMap_snd h u)
    (IsPullback.of_hasPullback f u)

end WeilConjectures.TraceFormula.Glue

end


