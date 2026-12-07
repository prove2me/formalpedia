-- Prove2me | Definitions.hex_50.hex_c1.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorWidthZero
-- name    : WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorWidthZero
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:00.538493+00:00
-- url     : https://prove2.me/theorems/50c119ad-dbd4-5320-aea0-ad67474fac22
-- title:
--   An object of the derived category of modules with Tor-amplitude in a single degree has flat cohomology in that degree
-- statement:
--   Let $R$ be a commutative ring. For a complex $P$ of $R$-modules, $N\mapsto P\otimes_RN$ is a functor to complexes.
--
--   - `mapRightHomologyIso_natTrans`: for a short complex $S$ and a natural transformation between two functors preserving its right homology, the isomorphisms $H(F(S))\cong F(H(S))$ are compatible with the transformation.
--   - `coefficientComplexFunctor`: the functor $N\mapsto P\otimes_RN$; `coefficientComplexFunctor_additive`: it is additive (instance).
--   - `coefficientNatTrans`: for $f\colon A\to B$, the natural transformation $-\otimes_RA\to-\otimes_RB$.
--   - `topHomologyIso_coefficient_naturality`: if the differential of $P$ out of degree $b$ is zero, the isomorphisms $H^b(P\otimes N)\cong H^b(P)\otimes N$ are natural in $N$.
--   - `tensor_coefficient_shortExact`: if the terms of $P$ are projective, $N\mapsto P\otimes_RN$ sends short exact sequences of modules to short exact sequences of complexes.
--   - `flat_top_homology_of_tensor_tests`: if $P$ is zero above degree $b$ with projective terms and $P\otimes_RN$ is exact in degree $b-1$ for every $N$, then $H^b(P)$ is a flat $R$-module.
--   - `moduleHasTorAmplitude_width_zero_flat`: if an object $K$ of the derived category has Tor-amplitude in $[a,a]$, then $H^a(K)$ is a flat $R$-module.
--
--   All declarations are in the namespace `ProjectiveCoeff.Tor`.
--
--   **Formalization Note.** $R$ is in `Type`, modules in universe $1$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[F.PreservesRightHomologyOf S]` is not a hypothesis of `tensor_coefficient_shortExact`; `[G.PreservesRightHomologyOf S]` is not a hypothesis of `tensor_coefficient_shortExact`.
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
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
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
import Definitions.hex_ef.hex_65.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTensor
import Definitions.hex_2d.hex_82.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorModule
import Definitions.hex_fb.hex_81.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorTop
import Definitions.hex_32.hex_84.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorUnit
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel
import Definitions.hex_60.hex_72.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorLocalized
import Definitions.hex_e2.hex_b2.Def_WeilConjectures_CurveTrace_PerfectTensor
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section RightNatural

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (S : ShortComplex C) {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesRightHomologyOf S] [G.PreservesRightHomologyOf S]


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.mapRightHomologyIso_natTrans (τ : F ⟶ G) :
    ShortComplex.homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso' G).hom =
      (S.mapHomologyIso' F).hom ≫ τ.app S.homology := by
  have he := (ShortComplex.RightHomologyMapData.natTransApp S.homologyData.right τ).homologyMap_eq
  dsimp only [ShortComplex.mapHomologyIso', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [he]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change (S.homologyData.right.map F).homologyIso.hom ≫
      τ.app S.homologyData.right.H ≫ G.map S.homologyData.right.homologyIso.inv =
    (S.homologyData.right.map F).homologyIso.hom ≫
      F.map S.homologyData.right.homologyIso.inv ≫ τ.app S.homology
  rw [← τ.naturality]

end RightNatural

variable {R : Type} [CommRing R]


def _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor (P : CochainComplex (ModuleCat.{1} R) ℤ) :
    ModuleCat.{1} R ⥤ CochainComplex (ModuleCat.{1} R) ℤ where
  obj N := ((WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).obj P
  map f := WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap P f.hom
  map_id N := WeilConjectures.CurveTrace.ProjectiveCoeff.map_id
  map_comp f g := (WeilConjectures.CurveTrace.ProjectiveCoeff.coefficientMap_comp P f.hom g.hom).symm

instance _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor_additive (P : CochainComplex (ModuleCat.{1} R) ℤ) :
    (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor P).Additive where
  map_add {A B} f g := by
    ext q : 1
    apply ModuleCat.hom_ext
    exact TensorProduct.map_add_right _ f.hom g.hom


def _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans {A B : ModuleCat.{1} R} (f : A ⟶ B) :
    WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) A ⟶ WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) B where
  app M := ModuleCat.ofHom (TensorProduct.map LinearMap.id f.hom)
  naturality {M N} g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext m a
    rfl


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso_coefficient_naturality
    (P : CochainComplex (ModuleCat.{1} R) ℤ) (b : ℤ) (hP : P.d b (b + 1) = 0)
    {A B : ModuleCat.{1} R} (f : A ⟶ B) :
    homologyMap ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor P).map f) b ≫
        (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) B) P b hP).hom =
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) A) P b hP).hom ≫
        (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans f).app (P.homology b) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.preservesRightHomology_of_g_zero (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) A) (P.sc b)
    (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_sc_g_zero P b hP)
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.preservesRightHomology_of_g_zero (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) B) (P.sc b)
    (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.top_sc_g_zero P b hP)
  exact WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.mapRightHomologyIso_natTrans (P.sc b) (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans f)


lemma _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensor_coefficient_shortExact
    (P : CochainComplex (ModuleCat.{1} R) ℤ) [∀ q : ℤ, Projective (P.X q)]
    (S : ShortComplex (ModuleCat.{1} R)) (hS : S.ShortExact) :
    (S.map (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor P)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro q
  letI : Module.Projective R (P.X q) := inferInstance
  letI : Module.Flat R (P.X q) := inferInstance
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (S.f.hom.lTensor (P.X q)) (S.g.hom.lTensor (P.X q))
    have he : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
    exact Module.Flat.lTensor_exact (P.X q) he
  · apply (ModuleCat.mono_iff_injective _).2
    change Function.Injective (S.f.hom.lTensor (P.X q))
    exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · apply (ModuleCat.epi_iff_surjective _).2
    change Function.Surjective (S.g.hom.lTensor (P.X q))
    exact LinearMap.lTensor_surjective (P.X q)
      ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.flat_top_homology_of_tensor_tests
    (P : CochainComplex (ModuleCat.{1} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ q : ℤ, Projective (P.X q)]
    (h : ∀ N : ModuleCat.{1} R, ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor P).obj N).ExactAt (b - 1)) :
    Module.Flat R (P.homology b) := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro A B _ _ _ _ f hf
  letI : PreservesFiniteColimits (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) A) :=
    WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensor_finiteColimits (R := R) (ModuleCat.of R A)
  letI : PreservesFiniteColimits (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) B) :=
    WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensor_finiteColimits (R := R) (ModuleCat.of R B)
  let f' := ModuleCat.ofHom f
  haveI : Mono f' := (ModuleCat.mono_iff_injective _).2 hf
  let S := ShortComplex.mk f' (cokernel.π f') (cokernel.condition f')
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f') }
  have hT := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.tensor_coefficient_shortExact P S hS
  have hz := (exactAt_iff_isZero_homology _ _).1 (h S.X₃)
  haveI : Mono (homologyMap ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientComplexFunctor P).map f') b) :=
    (hT.homology_exact₁ (b - 1) b (by change b - 1 + 1 = b; omega)).mono_g (hz.eq_of_src _ _)
  have hP : P.d b (b + 1) = 0 :=
    (P.isZero_of_isStrictlyLE b (b + 1) (by omega)).eq_of_tgt _ _
  have he := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso_coefficient_naturality P b hP f'
  haveI : Mono ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) (ModuleCat.of R A)) P b hP).hom ≫
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans f').app (P.homology b)) := by rw [← he]; infer_instance
  haveI : Mono ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans f').app (P.homology b)) :=
    (mono_comp_iff_of_isIso
      (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.topHomologyIso (WeilConjectures.CurveTrace.ProjectiveCoeff.extensionFunctor (R := R) (ModuleCat.of R A)) P b hP).hom
      ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans f').app (P.homology b))).1 inferInstance
  exact (ModuleCat.mono_iff_injective
    ((WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.coefficientNatTrans f').app (P.homology b))).1 inferInstance

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_width_zero_flat
    (K : DerivedCategory (ModuleCat.{1} R)) (bound a : ℤ) [K.IsLE bound]
    (h : WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.ModuleHasTorAmplitude K bound a a) :
    Module.Flat R ((DerivedCategory.homologyFunctor (ModuleCat.{1} R) a).obj K) := by
  letI := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_isLE K bound a a h
  let P := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.projectiveModel K a
  let e := WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.projectiveModelIso K a
  have ht := (WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.moduleHasTorAmplitude_iff_model K bound a a P e).1 h
  letI : Module.Flat R (P.homology a) :=
    WeilConjectures.CurveTrace.ProjectiveCoeff.Tor.flat_top_homology_of_tensor_tests P a (fun N => ht.2 N (a - 1) (Or.inl (by omega)))
  let eH : P.homology a ≅ (DerivedCategory.homologyFunctor (ModuleCat.{1} R) a).obj K :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{1} R) a).app P).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{1} R) a).mapIso e
  exact Module.Flat.of_linearEquiv eH.symm.toLinearEquiv

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor

end


