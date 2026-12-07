-- Prove2me | Definitions.hex_2f.hex_5a.Def_WeilConjectures_TraceFormula_GlueFibrationRfResidueSquareFibre
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfResidueSquareFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:21.170898+00:00
-- url     : https://prove2.me/theorems/2f5ace22-46f9-5c42-b20b-c94547460352
-- title:
--   The closed fibres over strict henselizations in a cartesian square form a cartesian square over the map of residue fields
-- statement:
--   Consider a cartesian square of schemes with $g\colon X\to Y$, $\pi\colon Y'\to Y$, $g'\colon X'\to Y'$, $\pi'\colon X'\to X$, with $g$ and $g'$ quasi-compact and quasi-separated. Let $\Omega$ be a separably closed field, $s'\colon\operatorname{Spec}\Omega\to Y'$ a geometric point and $s=s'\,;\pi$. Write $X_{(s)}$, $X'_{(s')}$ for the base changes of $X$, $X'$ to the spectra of the strict henselizations of $Y$ at $s$ and of $Y'$ at $s'$, and $X_0$, $X'_0$ for their closed fibres (base changes to the residue fields). Another bundle defines the morphism `ShStalk.phiY H s'` $\colon X'_{(s')}\to X_{(s)}$.
--
--   The file proves one statement.
--
--   - `TraceFormula.Glue.finitePoint_phiY_closedFibre_square`: there is a morphism $w\colon X'_0\to X_0$ compatible with `phiY` through the inclusions of the closed fibres, and such that the square formed by $w$, the two structure maps to the spectra of the residue fields, and the map of spectra of residue fields induced by $\pi$ is cartesian.
--
--   **Formalization Note.** Schemes and $\Omega$ are in universe $0$. The statement is an existence statement.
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
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_de.hex_b2.Def_WeilConjectures_TraceFormula_GlueFibrationRfResidueSquare
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false


theorem _root_.WeilConjectures.TraceFormula.Glue.finitePoint_phiY_closedFibre_square
    {X Y X' Y' : Scheme.{0}} {g : X ⟶ Y} {π : Y' ⟶ Y}
    {g' : X' ⟶ Y'} {π' : X' ⟶ X} (H : IsPullback π' g' g π)
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Y') :
    let s := s' ≫ π
    let q := pullback.snd g (WeilConjectures.Etale.ShStalk.tc s)
    let q' := pullback.snd g' (WeilConjectures.Etale.ShStalk.tc s')
    let i₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s))))
    let i₀' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s'))))
    let km := Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s'))
    ∃ w : pullback q' i₀' ⟶ pullback q i₀,
      w ≫ pullback.fst q i₀ = pullback.fst q' i₀' ≫ WeilConjectures.Etale.ShStalk.phiY H s' ∧
      IsPullback w (pullback.snd q' i₀') (pullback.snd q i₀) km := by
  let s := s' ≫ π
  let q := pullback.snd g (WeilConjectures.Etale.ShStalk.tc s)
  let q' := pullback.snd g' (WeilConjectures.Etale.ShStalk.tc s')
  let i₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s))))
  let i₀' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s'))))
  let km := Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s'))
  let i := pullback.fst q i₀
  let r := pullback.snd q i₀
  let i' := pullback.fst q' i₀'
  let r' := pullback.snd q' i₀'
  let φ := WeilConjectures.Etale.ShStalk.phiY H s'
  have hφ : φ ≫ q = q' ≫ WeilConjectures.Etale.ShStalk.psi π s' := WeilConjectures.Etale.ShStalk.phiY_snd H s'
  have hpsi : i₀' ≫ WeilConjectures.Etale.ShStalk.psi π s' = km ≫ i₀ := WeilConjectures.TraceFormula.Glue.strict_residue_map_square π s'
  let w : pullback q' i₀' ⟶ pullback q i₀ :=
    pullback.lift (i' ≫ φ) (r' ≫ km) (by
      simp only [Category.assoc]
      rw [hφ, ← Category.assoc i' q', pullback.condition, Category.assoc, hpsi])
  have hw : w ≫ i = i' ≫ φ := pullback.lift_fst _ _ _
  have hw' : w ≫ r = r' ≫ km := pullback.lift_snd _ _ _
  have hZ : IsPullback i r q i₀ := IsPullback.of_hasPullback q i₀
  have hZ' : IsPullback i' r' q' i₀' := IsPullback.of_hasPullback q' i₀'
  have hout : IsPullback (w ≫ i) r' q (km ≫ i₀) := by
    rw [hw, ← hpsi]
    exact hZ'.paste_horiz (WeilConjectures.Etale.ShStalk.isPullback_phiY H s')
  exact ⟨w, hw, IsPullback.of_right hout hw' hZ⟩

end WeilConjectures.TraceFormula.Glue

end


