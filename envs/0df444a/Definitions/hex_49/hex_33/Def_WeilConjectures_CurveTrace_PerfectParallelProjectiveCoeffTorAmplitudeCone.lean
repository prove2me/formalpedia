-- Prove2me | Definitions.hex_49.hex_33.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorAmplitudeCone
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorAmplitudeCone
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:18.877127+00:00
-- url     : https://prove2.me/theorems/4933ec2a-c047-522c-8f53-9d5226496bf4
-- title:
--   The cone of a map from projectives placed in degree $b$, surjective on $H^b$, to a complex of Tor-amplitude in $[a,b]$ with $a<b$ has Tor-amplitude in $[a,b-1]$
-- statement:
--   Complexes are cochain complexes indexed by $\mathbb Z$; a complex is `IsLE b` if its cohomology vanishes in degrees $>b$. A complex $K$ of modules over a commutative ring $R$, with cohomology zero above an integer `bound`, has Tor-amplitude in $[a,b]$ (`ModuleHasTorAmplitude`) if $a\le b$ and, for every $R$-module $N$, the tensor product of $N$ with the chosen projective model of $K$ is exact in every degree outside $[a,b]$.
--
--   - `ProjectiveCoeff.Tor.cone_isLE_of_single`: in an abelian category, let $u\colon S\to K$ be a morphism of complexes with $K$ `IsLE b` and $S^q=0$ for $q\ne b$; then the mapping cone of $u$ is `IsLE b`.
--   - `ProjectiveCoeff.Tor.cone_projective`: in an abelian category, if all terms of $S$ and of $P$ are projective, every term of the mapping cone of a morphism $S\to P$ is projective.
--   - `ProjectiveCoeff.Tor.moduleCone_hasTorAmplitude`: let $R$ be a commutative ring, $u\colon S\to K$ a morphism of complexes of $R$-modules and $a<b$ integers. Suppose $K$ is `IsLE b`, every term of $S$ is projective, $S^q=0$ for $q\ne b$, $H^b(u)$ is an epimorphism, and the class of $K$ in the derived category has Tor-amplitude in $[a,b]$ (with bound $b$). Then the class of the mapping cone of $u$ has Tor-amplitude in $[a,b-1]$ (with bound $b$).
--
--   **Formalization Note.** The first two lemmas hold in any abelian category (universe polymorphic). In the third, $R$ is in `Type` and modules are in universe $1$; the boundedness instance of the cone needed to state the conclusion is supplied by `cone_isLE_of_single`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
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
import Definitions.hex_9a.hex_ec.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorCone
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel
import Definitions.hex_60.hex_72.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorLocalized
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section Bounds

variable {C : Type*} [Category* C] [Abelian C]


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_isLE_of_single
    {S K : CochainComplex C ℤ} (u : S ⟶ K) (b : ℤ) [K.IsLE b]
    (hS : ∀ q : ℤ, q ≠ b → IsZero (S.X q)) :
    (CochainComplex.mappingCone u).IsLE b := by
  rw [CochainComplex.isLE_iff]
  intro q hq
  exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_exactAt_of_exactAt u q (K.exactAt_of_isLE b q hq)
    (ExactAt.of_isZero (hS (q + 1) (by omega)))


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_projective {S P : CochainComplex C ℤ} (f : S ⟶ P)
    [∀ q : ℤ, Projective (S.X q)] [∀ q : ℤ, Projective (P.X q)] (q : ℤ) :
    Projective ((CochainComplex.mappingCone f).X q) :=
  Projective.of_iso (homotopyCofiber.XIsoBiprod f q (q + 1) rfl).symm inferInstance

end Bounds

variable {R : Type} [CommRing R]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleCone_hasTorAmplitude
    {S K : CochainComplex (ModuleCat.{1} R) ℤ} (u : S ⟶ K)
    (a b : ℤ) (hab : a < b) [K.IsLE b]
    [∀ q : ℤ, Projective (S.X q)]
    (hS : ∀ q : ℤ, q ≠ b → IsZero (S.X q))
    [Epi (homologyMap u b)]
    (hK : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.ModuleHasTorAmplitude (DerivedCategory.Q.obj K) b a b) :
    letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_isLE_of_single u b hS
    WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.ModuleHasTorAmplitude (DerivedCategory.Q.obj (CochainComplex.mappingCone u)) b a (b - 1) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_isLE_of_single u b hS
  haveI : S.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro q hq
    exact hS q (by omega)
  haveI : S.IsKProjective := CochainComplex.isKProjective_of_projective S b
  let P := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.projectiveModel (DerivedCategory.Q.obj K) b
  let eP := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.projectiveModelIso (DerivedCategory.Q.obj K) b
  obtain ⟨f, hf⟩ := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.exists_chainMap_of_KProjective (DerivedCategory.Q.map u ≫ eP.inv)
  haveI : Epi (homologyMap f b) := by
    haveI : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{1} R) b).map
        (DerivedCategory.Q.map u)) := by
      apply (epi_comp_iff_of_isIso _
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} R) b).hom.app K)).mp
      rw [DerivedCategory.homologyFunctorFactors_hom_naturality]
      infer_instance
    haveI : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{1} R) b).map
        (DerivedCategory.Q.map f)) := by
      rw [hf, Functor.map_comp]
      infer_instance
    have he := DerivedCategory.homologyFunctorFactors_hom_naturality f b
    haveI : Epi ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} R) b).hom.app S ≫
        homologyMap f b) := by rw [← he]; infer_instance
    exact epi_of_epi
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} R) b).hom.app S)
      (homologyMap f b)
  let T₁ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)
  let T₂ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle u)
  let e : DerivedCategory.Q.obj (CochainComplex.mappingCone f) ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCone u) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T₁ T₂
      (DerivedCategory.mappingCone_triangle_distinguished f)
      (DerivedCategory.mappingCone_triangle_distinguished u) (Iso.refl _) eP (by
        change DerivedCategory.Q.map f ≫ eP.hom = 𝟙 _ ≫ DerivedCategory.Q.map u
        rw [hf]
        simp))
  haveI : ∀ q : ℤ, Projective ((CochainComplex.mappingCone f).X q) := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.cone_projective f
  haveI : (CochainComplex.mappingCone f).IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro q hq
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨hS (q + 1) (by omega), P.isZero_of_isStrictlyLE b q hq⟩
  haveI : (CochainComplex.mappingCone f).IsKProjective :=
    CochainComplex.isKProjective_of_projective _ b
  apply (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_iff_model _ b a (b - 1) _ e).2
  refine ⟨by omega, ?_⟩
  intro N q hq
  have ht := (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_iff_model _ b a b P eP).1 hK
  exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensorCone_exactOutside N f a b hab hS
    ((P.isZero_of_isStrictlyLE b (b + 1) (by omega)).eq_of_tgt _ _) (ht.2 N) q hq

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

end


