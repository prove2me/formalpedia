-- Prove2me | Definitions.hex_de.hex_b2.Def_WeilConjectures_TraceFormula_GlueFibrationRfResidueSquare
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfResidueSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:57:35.441487+00:00
-- url     : https://prove2.me/theorems/deb272e5-b0c9-51fa-9c27-3315bdf050be
-- title:
--   The map of strict henselizations induced by a morphism is compatible with the residue fields
-- statement:
--   Let $\pi\colon Y'\to Y$ be a morphism of schemes, $\Omega$ a separably closed field and $s'\colon\operatorname{Spec}\Omega\to Y'$ a geometric point, with image $s=s'\,;\pi$ in $Y$. Write $\mathcal O^{\mathrm{sh}}_{s'}$, $\mathcal O^{\mathrm{sh}}_s$ for the strict henselizations, $\rho\colon\mathcal O^{\mathrm{sh}}_s\to\mathcal O^{\mathrm{sh}}_{s'}$ for the induced ring map (`ShStalk.rho`) and $\bar\rho$ for the induced map of residue fields (`Proj.kmapG`).
--
--   - `strict_residue_map_ring_square`: $\rho$ followed by the residue map of $\mathcal O^{\mathrm{sh}}_{s'}$ equals the residue map of $\mathcal O^{\mathrm{sh}}_s$ followed by $\bar\rho$.
--   - `strict_residue_map_square`: the same square on spectra: the closed point of $\operatorname{Spec}\mathcal O^{\mathrm{sh}}_{s'}$ followed by $\operatorname{Spec}\rho$ equals $\operatorname{Spec}\bar\rho$ followed by the closed point of $\operatorname{Spec}\mathcal O^{\mathrm{sh}}_s$. All declarations are in the namespace `TraceFormula.Glue`.
--
--   **Formalization Note.** Schemes and $\Omega$ are in universe $0$.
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
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

open WeilConjectures.TraceFormula.Proj

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

variable {Y Y' : Scheme.{0}} (π : Y' ⟶ Y)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Y')


theorem _root_.WeilConjectures.TraceFormula.Glue.strict_residue_map_ring_square :
    WeilConjectures.Etale.ShStalk.rho π s' ≫ CommRingCat.ofHom (IsLocalRing.residue (WeilConjectures.Etale.OSh s')) =
      CommRingCat.ofHom (IsLocalRing.residue (WeilConjectures.Etale.OSh (s' ≫ π))) ≫
        CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s') := by
  apply CommRingCat.hom_ext
  exact (IsLocalRing.ResidueField.map_comp_residue (WeilConjectures.Etale.ShStalk.rho π s').hom).symm


theorem _root_.WeilConjectures.TraceFormula.Glue.strict_residue_map_square :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh s')))) ≫
        WeilConjectures.Etale.ShStalk.psi π s' =
      Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s')) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (WeilConjectures.Etale.OSh (s' ≫ π))))) := by
  change Spec.map (CommRingCat.ofHom (IsLocalRing.residue (WeilConjectures.Etale.OSh s'))) ≫
      Spec.map (WeilConjectures.Etale.ShStalk.rho π s') =
    Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Proj.kmapG π s')) ≫
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue (WeilConjectures.Etale.OSh (s' ≫ π))))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (WeilConjectures.TraceFormula.Glue.strict_residue_map_ring_square π s')

end WeilConjectures.TraceFormula.Glue

end


