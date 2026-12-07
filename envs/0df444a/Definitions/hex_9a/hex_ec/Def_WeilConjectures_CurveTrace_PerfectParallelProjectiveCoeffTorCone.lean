-- Prove2me | Definitions.hex_9a.hex_ec.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorCone
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:57.794435+00:00
-- url     : https://prove2.me/theorems/9aec8811-48de-523d-9280-928db27296b6
-- title:
--   Exactness of a mapping cone in a degree, and of its tensor products outside a shortened range
-- statement:
--   Let $f\colon K\to L$ be a morphism of cochain complexes indexed by $\mathbb Z$ in an abelian category.
--
--   - `cone_exactAt_of_exactAt`: if $L$ is exact in degree $q$ and $K$ is exact in degree $q+1$, the mapping cone of $f$ is exact in degree $q$.
--   - `cone_exactAt_of_top_epi`: if $H^q(f)$ is an epimorphism and $K$ is exact in degree $q+1$, the mapping cone of $f$ is exact in degree $q$.
--   - `tensorCone_exactOutside`: let $R$ be a commutative ring, $N$ an $R$-module, $f\colon K\to L$ a morphism of complexes of $R$-modules, $a<b$ integers, with $K$ zero outside degree $b$, the differential of $L$ out of degree $b$ zero, and $H^b(f)$ an epimorphism. If $L\otimes_RN$ is exact in degrees $q<a$ and $q>b$, then $\operatorname{cone}(f)\otimes_RN$ is exact in degrees $q<a$ and $q>b-1$.
--
--   All declarations are in the namespace `ProjectiveCoeff.Tor`.
--
--   **Formalization Note.** For modules, $R$ is in `Type` and modules in universe $1$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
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
import Definitions.hex_2d.hex_82.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorModule
import Definitions.hex_fb.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorTop
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Cone

variable {C : Type*} [Category* C] [Abelian C]
  {K L : CochainComplex C ℤ} (f : K ⟶ L)


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_exactAt_of_exactAt (q : ℤ) (hL : L.ExactAt q)
    (hK : K.ExactAt (q + 1)) : (CochainComplex.mappingCone f).ExactAt q := by
  letI := HasDerivedCategory.standard C
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  have hzL : IsZero ((DerivedCategory.homologyFunctor C q).obj T.obj₂) :=
    ((exactAt_iff_isZero_homology L q).1 hL).of_iso
      ((DerivedCategory.homologyFunctorFactors C q).app L)
  have hzK : IsZero ((DerivedCategory.homologyFunctor C (q + 1)).obj T.obj₁) :=
    ((exactAt_iff_isZero_homology K (q + 1)).1 hK).of_iso
      ((DerivedCategory.homologyFunctorFactors C (q + 1)).app K)
  have hz := (DerivedCategory.HomologySequence.exact₃ T hT q (q + 1)).isZero_X₂
    (hzL.eq_of_src _ _) (hzK.eq_of_tgt _ _)
  rw [exactAt_iff_isZero_homology]
  exact hz.of_iso ((DerivedCategory.homologyFunctorFactors C q).app
    (CochainComplex.mappingCone f)).symm


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_exactAt_of_top_epi (q : ℤ) [Epi (homologyMap f q)]
    (hK : K.ExactAt (q + 1)) : (CochainComplex.mappingCone f).ExactAt q := by
  letI := HasDerivedCategory.standard C
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)
  have hT := DerivedCategory.mappingCone_triangle_distinguished f
  haveI : Epi ((DerivedCategory.homologyFunctor C q).map T.mor₁) := by
    apply (epi_comp_iff_of_isIso _ ((DerivedCategory.homologyFunctorFactors C q).hom.app L)).mp
    change Epi ((DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f) ≫ _)
    rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
    infer_instance
  have hzL := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT q).1
    (inferInstance : Epi ((DerivedCategory.homologyFunctor C q).map T.mor₁))
  have hzK : IsZero ((DerivedCategory.homologyFunctor C (q + 1)).obj T.obj₁) :=
    ((exactAt_iff_isZero_homology K (q + 1)).1 hK).of_iso
      ((DerivedCategory.homologyFunctorFactors C (q + 1)).app K)
  have hz := (DerivedCategory.HomologySequence.exact₃ T hT q (q + 1)).isZero_X₂
    hzL (hzK.eq_of_tgt _ _)
  rw [exactAt_iff_isZero_homology]
  exact hz.of_iso ((DerivedCategory.homologyFunctorFactors C q).app
    (CochainComplex.mappingCone f)).symm

end Cone

variable {R : Type} [CommRing R] (N : ModuleCat.{1} R)


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensorCone_exactOutside
    {K L : CochainComplex (ModuleCat.{1} R) ℤ} (f : K ⟶ L) (a b : ℤ) (hab : a < b)
    (hK : ∀ q : ℤ, q ≠ b → IsZero (K.X q))
    (hL : L.d b (b + 1) = 0) [Epi (homologyMap f b)]
    (ht : ∀ q : ℤ, q < a ∨ b < q →
      (((WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).obj L).ExactAt q) :
    ∀ q : ℤ, q < a ∨ b - 1 < q →
      (((WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.mappingCone f)).ExactAt q := by
  let F := WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) N
  let f' := (F.mapHomologicalComplex (.up ℤ)).map f
  intro q hq
  have hcone : (CochainComplex.mappingCone f').ExactAt q := by
    by_cases hqb : q = b
    · subst q
      haveI : Epi (homologyMap f' b) := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensor_top_homologyMap_epi N f b
        ((hK (b + 1) (by omega)).eq_of_tgt _ _) hL
      exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_exactAt_of_top_epi f' b
        (ExactAt.of_isZero (F.map_isZero (hK (b + 1) (by omega))))
    · exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_exactAt_of_exactAt f' q (ht q (by omega))
        (ExactAt.of_isZero (F.map_isZero (hK (q + 1) (by omega))))
  exact hcone.of_iso (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensorConeIso N f).symm

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

end


