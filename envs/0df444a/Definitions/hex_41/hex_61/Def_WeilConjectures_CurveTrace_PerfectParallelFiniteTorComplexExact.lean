-- Prove2me | Definitions.hex_41.hex_61.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExact
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:31.639692+00:00
-- url     : https://prove2.me/theorems/41614cf4-3411-5922-9c01-41b0d4a3afa9
-- title:
--   The total complex of a double complex of abelian groups, and the total complex of Godement sections of a complex of sheaves, preserve short exact sequences
-- statement:
--   Double complexes are double complexes of abelian groups with both directions indexed by $\mathbb Z$; their total complex is formed with direct sums along the diagonals.
--
--   - `CoefficientComplex.Bicomplex`, `CoefficientComplex.totalAb`: the category of such double complexes and the total complex functor (abbreviations); `totalAb_additive`: it is additive (instance).
--   - `CoefficientComplex.Diagonal`, `CoefficientComplex.diagonalFunctor`: for an integer $q$, the set of pairs $(i,j)$ with $i+j=q$, and the functor sending a double complex to the family of its terms on that diagonal; it is additive and preserves finite limits and finite colimits (instances `diagonal_additive`, `diagonal_finiteLimits`, `diagonal_finiteColimits`).
--   - `CoefficientComplex.totalEvalIso`: the degree-$q$ term of the total complex is naturally the colimit (direct sum) of the diagonal family.
--   - `CoefficientComplex.totalAb_shortExact`: the total complex functor sends short exact sequences of double complexes to short exact sequences of complexes.
--
--   Let $X$ be a scheme; `abelianTotalFunctor X` sends a complex of abelian sheaves on the small étale site of $X$ to the total complex of the global sections of the Godement resolutions of its terms.
--
--   - `CoefficientComplex.abelianTotal_additive`: this functor is additive (instance).
--   - `CoefficientComplex.abelianTotal_shortExact`: it sends short exact sequences of complexes of sheaves to short exact sequences of complexes of abelian groups.
--
--   **Formalization Note.** Abelian groups are in universe $1$, schemes in universe $0$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_f2.Def_WeilConjectures_CurveTrace_PerfectExtendShortExact
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_0d.hex_14.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsExact
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace.CoefficientComplex

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

abbrev _root_.WeilConjectures.CurveTrace.CoefficientComplex.Bicomplex := HomologicalComplex₂ Ab.{1} (ComplexShape.up ℤ) (ComplexShape.up ℤ)

abbrev _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalAb := HomologicalComplex₂.totalFunctor Ab.{1}
  (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalAb_additive : WeilConjectures.CurveTrace.CoefficientComplex.totalAb.Additive where
  map_add {B C} f g := by
    ext q : 1
    apply HomologicalComplex₂.total.hom_ext (K := B)
    intro i j hij
    change B.ιTotal _ i j q hij ≫ (HomologicalComplex₂.total.map (f + g) _).f q =
      B.ιTotal _ i j q hij ≫ ((HomologicalComplex₂.total.map f _).f q +
        (HomologicalComplex₂.total.map g _).f q)
    rw [Preadditive.comp_add, HomologicalComplex₂.ιTotal_map,
      HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.ιTotal_map]
    simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp]

abbrev _root_.WeilConjectures.CurveTrace.CoefficientComplex.Diagonal (q : ℤ) := {ij : ℤ × ℤ //
  ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ij = q}

def _root_.WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor (q : ℤ) : WeilConjectures.CurveTrace.CoefficientComplex.Bicomplex ⥤ (Discrete (WeilConjectures.CurveTrace.CoefficientComplex.Diagonal q) ⥤ Ab.{1}) where
  obj B := Discrete.functor (B.toGradedObject.mapObjFun
    (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) q)
  map f := Discrete.natTrans (fun ij => (f.f ij.as.val.1).f ij.as.val.2)

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.diagonal_additive (q : ℤ) : (WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q).Additive where
  map_add {B C} f g := by ext ij : 1; rfl

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.diagonal_finiteLimits (q : ℤ) : PreservesFiniteLimits (WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q) where
  preservesFiniteLimits J _ _ := preservesLimitsOfShape_of_evaluation _ _ (fun ⟨ij⟩ => by
    change PreservesLimitsOfShape J (HomologicalComplex.eval (CochainComplex Ab.{1} ℤ) (ComplexShape.up ℤ) ij.val.1 ⋙
      HomologicalComplex.eval Ab.{1} (ComplexShape.up ℤ) ij.val.2)
    infer_instance)

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.diagonal_finiteColimits (q : ℤ) : PreservesFiniteColimits (WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q) where
  preservesFiniteColimits J _ _ := preservesColimitsOfShape_of_evaluation _ _ (fun ⟨ij⟩ => by
    change PreservesColimitsOfShape J (HomologicalComplex.eval (CochainComplex Ab.{1} ℤ) (ComplexShape.up ℤ) ij.val.1 ⋙
      HomologicalComplex.eval Ab.{1} (ComplexShape.up ℤ) ij.val.2)
    infer_instance)


def _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalEvalIso (q : ℤ) : WeilConjectures.CurveTrace.CoefficientComplex.totalAb ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) q ≅
    WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q ⋙ colim :=
  NatIso.ofComponents (fun B =>
    show (B.total (ComplexShape.up ℤ)).X q ≅ colimit ((WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q).obj B) from Iso.refl _) (by
    intro B C f
    change (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)).f q ≫ 𝟙 _ =
      𝟙 _ ≫ colim.map ((WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q).map f)
    rw [Category.comp_id, Category.id_comp]
    apply Sigma.hom_ext
    intro ij
    change B.ιTotal _ ij.val.1 ij.val.2 q ij.property ≫ _ = _
    rw [HomologicalComplex₂.ιTotal_map]
    exact (ι_colimMap ((WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q).map f) (Discrete.mk ij)).symm)

theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.totalAb_shortExact (S : ShortComplex WeilConjectures.CurveTrace.CoefficientComplex.Bicomplex) (hS : S.ShortExact) :
    (S.map WeilConjectures.CurveTrace.CoefficientComplex.totalAb).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (WeilConjectures.CurveTrace.CoefficientComplex.totalEvalIso q)).symm
    ((hS.map_of_exact (WeilConjectures.CurveTrace.CoefficientComplex.diagonalFunctor q)).map_of_exact colim)

variable (X : Scheme.{0})

instance _root_.WeilConjectures.CurveTrace.CoefficientComplex.abelianTotal_additive : (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor X).Additive := by
  unfold WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor
  infer_instance


theorem _root_.WeilConjectures.CurveTrace.CoefficientComplex.abelianTotal_shortExact (S : ShortComplex (CochainComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf X) ℤ))
    (hS : S.ShortExact) : (S.map (WeilConjectures.CurveTrace.CoefficientComplex.abelianTotalFunctor X)).ShortExact := by
  change ((S.map (WeilConjectures.CurveTrace.CoefficientComplex.bicomplexFunctor X)).map WeilConjectures.CurveTrace.CoefficientComplex.totalAb).ShortExact
  apply WeilConjectures.CurveTrace.CoefficientComplex.totalAb_shortExact
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  change ((S.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)).map (WeilConjectures.CurveTrace.CoefficientComplex.sectionsFunctor X)).ShortExact
  exact WeilConjectures.CurveTrace.extendNat_shortExact _ (WeilConjectures.CurveTrace.Godement.normalizedNatSections_shortExact X
    (S.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) i))
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i))

end WeilConjectures.CurveTrace.CoefficientComplex

end


