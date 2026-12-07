-- Prove2me | Definitions.hex_b5.hex_5b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexSingleRow
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexSingleRow
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:22.040182+00:00
-- url     : https://prove2.me/theorems/b55b200a-c4b4-552f-99c3-aafb985b0b77
-- title:
--   A complex is isomorphic to the total complex of the double complex having it as its only row
-- statement:
--   Let $D$ be a cochain complex of abelian groups indexed by $\mathbb Z$.
--
--   - `singleRow`: the double complex with $D$ placed in degree $0$ of the first direction and zero elsewhere (an abbreviation).
--   - `rowZeroIso`: the isomorphism between the row of index $0$ of `singleRow D` and $D$ (an abbreviation).
--   - `singleRowInclusion`: the morphism of complexes from $D$ to the total complex of `singleRow D`, given in degree $q$ by the inclusion of the summand of bidegree $(0,q)$.
--   - `singleRowRetractionTerm`: for each $q$, the map from the degree-$q$ term of the total complex to $D^q$ that is the identification on the summand of bidegree $(0,q)$ and zero on the others.
--   - `singleRowInclusion_term_isIso`: each component of `singleRowInclusion` is an isomorphism. Registered as an instance.
--   - `singleRowTotalIso`: the resulting isomorphism of complexes between $D$ and the total complex of `singleRow D`.
--
--   **Formalization Note.** Abelian groups are in universe $1$; total complexes are those of Mathlib (`HomologicalComplex₂.total`).
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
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
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 100000

variable (D : CochainComplex Ab.{1} ℤ)

abbrev _root_.WeilConjectures.CurveTrace.CoefficientComplex.singleRow : HomologicalComplex₂ Ab.{1} (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (CochainComplex.singleFunctor (CochainComplex Ab.{1} ℤ) 0).obj D

abbrev _root_.WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso : (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).X 0 ≅ D :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 D


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.singleRowInclusion : D ⟶ (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).total (ComplexShape.up ℤ) where
  f q := (WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).inv.f q ≫ (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).ιTotal (ComplexShape.up ℤ) 0 q q (by simp)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    change ((WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).inv.f i ≫ (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).ιTotal _ 0 i i _) ≫
      ((WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).D₁ _ i (i + 1) + (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).D₂ _ i (i + 1)) = _
    rw [Category.assoc, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
      HomologicalComplex₂.ι_D₂]
    have hz : (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).d₁ (ComplexShape.up ℤ) 0 i (i + 1) = 0 := by
      simp [HomologicalComplex₂.d₁, WeilConjectures.CurveTrace.CoefficientComplex.singleRow]
    rw [hz, zero_add]
    rw [(WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).d₂_eq (ComplexShape.up ℤ) 0 (i₂ := i) (i₂' := i + 1) rfl
      (i₁₂ := i + 1) (by simp)]
    have hs : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (0, i) = 1 := rfl
    rw [hs, one_smul, ← Category.assoc, (WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).inv.comm i (i + 1), Category.assoc]

def _root_.WeilConjectures.CurveTrace.CoefficientComplex.singleRowRetractionTerm (q : ℤ) : ((WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).total (ComplexShape.up ℤ)).X q ⟶ D.X q :=
  (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).totalDesc (fun i j hij => if hi : i = 0 then
    ((WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).XIsoOfEq hi).hom.f j ≫ (WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).hom.f j ≫
      (D.XIsoOfEq (by subst i; change 0 + j = q at hij; omega)).hom else 0)

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.singleRowInclusion_term_isIso (q : ℤ) : IsIso ((WeilConjectures.CurveTrace.CoefficientComplex.singleRowInclusion D).f q) := by
  refine ⟨⟨WeilConjectures.CurveTrace.CoefficientComplex.singleRowRetractionTerm D q, ?_, ?_⟩⟩
  · change ((WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).inv.f q ≫ (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).ιTotal _ 0 q q _) ≫ _ = _
    simp only [Category.assoc, WeilConjectures.CurveTrace.CoefficientComplex.singleRowRetractionTerm, HomologicalComplex₂.ι_totalDesc,
      dif_pos rfl, dite_true, ite_true, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, HomologicalComplex.id_f, Category.id_comp,
      Category.comp_id]
    exact congrArg (fun a => a.f q) (WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).inv_hom_id
  · apply HomologicalComplex₂.total.hom_ext (K := WeilConjectures.CurveTrace.CoefficientComplex.singleRow D)
    intro i j hij
    by_cases hi : i = 0
    · subst i
      have hj : j = q := by change 0 + j = q at hij; omega
      subst j
      simp only [WeilConjectures.CurveTrace.CoefficientComplex.singleRowRetractionTerm, HomologicalComplex₂.ι_totalDesc_assoc, HomologicalComplex₂.ι_totalDesc,
        dif_pos rfl, dite_true, ite_true, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, HomologicalComplex.id_f, Category.id_comp,
        Category.comp_id, WeilConjectures.CurveTrace.CoefficientComplex.singleRowInclusion]
      have h := congrArg (fun a => a.f q) (WeilConjectures.CurveTrace.CoefficientComplex.rowZeroIso D).hom_inv_id
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
      rw [← Category.assoc, h, Category.id_comp]
    · have hz : IsZero (((WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).X i).X j) :=
        (HomologicalComplex.eval Ab.{1} (ComplexShape.up ℤ) j).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 D i hi)
      exact hz.eq_of_src _ _


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.singleRowTotalIso : D ≅ (WeilConjectures.CurveTrace.CoefficientComplex.singleRow D).total (ComplexShape.up ℤ) := by
  let := HomologicalComplex.Hom.isIso_of_components (WeilConjectures.CurveTrace.CoefficientComplex.singleRowInclusion D)
  exact asIso (WeilConjectures.CurveTrace.CoefficientComplex.singleRowInclusion D)

end WeilConjectures.CurveTrace.CoefficientComplex

end


