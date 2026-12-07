-- Prove2me | Definitions.hex_fb.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorTop
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorTop
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:20.893072+00:00
-- url     : https://prove2.me/theorems/fb81764f-c459-5c48-b955-b55d621eb901
-- title:
--   A right exact functor commutes with cohomology in a degree where the outgoing differential vanishes
-- statement:
--   Let $\mathcal C$, $\mathcal D$ be abelian categories and $F\colon\mathcal C\to\mathcal D$ an additive functor preserving finite colimits. Let $K$ be a cochain complex in $\mathcal C$ indexed by $\mathbb Z$ and $b$ an integer with $d^b\colon K^b\to K^{b+1}$ equal to zero.
--
--   - `top_sc_g_zero`, `preservesRightHomology_of_g_zero`: the short complex of $K$ at $b$ has zero second map, and $F$ preserves the right homology of a short complex whose second map is zero.
--   - `topHomologyIso`: the isomorphism $H^b(F(K))\cong F(H^b(K))$.
--   - `topHomologyIso_naturality`: it is natural with respect to morphisms $K\to L$ between complexes with vanishing differential out of degree $b$.
--   - `top_homologyMap_epi`: if $f\colon K\to L$ is such a morphism and $H^b(f)$ is an epimorphism, then $H^b(F(f))$ is an epimorphism.
--   - `tensor_top_homologyMap_epi`: the same for $F=-\otimes_RN$ on modules over a commutative ring $R$.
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
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section RightExact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_sc_g_zero (K : CochainComplex C ℤ) (b : ℤ) (hK : K.d b (b + 1) = 0) :
    (K.sc b).g = 0 := by
  change K.d b ((ComplexShape.up ℤ).next b) = 0
  rwa [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel b (b + 1) by simp)]


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.preservesRightHomology_of_g_zero (S : ShortComplex C) (hg : S.g = 0) :
    F.PreservesRightHomologyOf S := by
  let h := S.rightHomologyData
  have he : h.g' = 0 := by
    apply (cancel_epi h.p).1
    simpa only [ShortComplex.RightHomologyData.p_g', comp_zero] using hg
  letI : h.IsPreservedBy F :=
    { f := inferInstance
      g' := preservesKernel_zero' F h.g' he }
  exact Functor.PreservesRightHomologyOf.mk' F h


def _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso (K : CochainComplex C ℤ) (b : ℤ) (hK : K.d b (b + 1) = 0) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).homology b ≅ F.obj (K.homology b) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.preservesRightHomology_of_g_zero F (K.sc b) (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_sc_g_zero K b hK)
  exact (K.sc b).mapHomologyIso' F


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b : ℤ)
    (hK : K.d b (b + 1) = 0) (hL : L.d b (b + 1) = 0) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) b ≫
        (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso F L b hL).hom =
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso F K b hK).hom ≫ F.map (homologyMap f b) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.preservesRightHomology_of_g_zero F (K.sc b) (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_sc_g_zero K b hK)
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.preservesRightHomology_of_g_zero F (L.sc b) (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_sc_g_zero L b hL)
  exact ShortComplex.mapHomologyIso'_hom_naturality
    ((shortComplexFunctor C (.up ℤ) b).map f) F


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_homologyMap_epi
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b : ℤ)
    (hK : K.d b (b + 1) = 0) (hL : L.d b (b + 1) = 0)
    [Epi (homologyMap f b)] :
    Epi (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) b) := by
  have he := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso_naturality F f b hK hL
  haveI : Epi (homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f) b ≫
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso F L b hL).hom) := by
    rw [he]
    infer_instance
  exact (epi_comp_iff_of_isIso _ (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso F L b hL).hom).1 inferInstance

end RightExact

variable {R : Type} [CommRing R] (N : ModuleCat.{1} R)


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensor_top_homologyMap_epi
    {K L : CochainComplex (ModuleCat.{1} R) ℤ} (f : K ⟶ L) (b : ℤ)
    (hK : K.d b (b + 1) = 0) (hL : L.d b (b + 1) = 0)
    [Epi (homologyMap f b)] :
    Epi (homologyMap (((WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).map f) b) :=
  WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_homologyMap_epi (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) N) f b hK hL

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

end


