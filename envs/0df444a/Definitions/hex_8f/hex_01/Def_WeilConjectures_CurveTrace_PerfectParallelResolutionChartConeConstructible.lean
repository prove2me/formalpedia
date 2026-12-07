-- Prove2me | Definitions.hex_8f.hex_01.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartConeConstructible
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartConeConstructible
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:18.481478+00:00
-- url     : https://prove2.me/theorems/8f01b82a-86de-5d2f-8457-8780245bc70b
-- title:
--   If the cohomology sheaves of the first two vertices of a distinguished triangle of sheaves of $\mathbb Z/n$-modules are constructible torsion, so are those of the third vertex
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. Sheaves of $\mathbb Z/n$-modules are taken on the small étale site of $X$ and form the category `Coefficients.Sheaves X n`; `Coefficients.forgetFunctor` sends such a sheaf to its underlying abelian sheaf. A sheaf is constructible torsion if its underlying abelian sheaf satisfies `IsConstructibleTorsion`.
--
--   - `ResolutionChart.coefficientTriangle_third_constructible`: let $T$ be a distinguished triangle in the derived category of sheaves of $\mathbb Z/n$-modules; if all cohomology sheaves of its first and second vertices are constructible torsion, all cohomology sheaves of its third vertex are.
--   - `ResolutionChart.coefficientCone_homology_constructible`: let $f\colon C\to D$ be a morphism of complexes; if all cohomology sheaves of $C$ and of $D$ are constructible torsion, all cohomology sheaves of the mapping cone of $f$ are.
--   - `ResolutionChart.topCone_homology_constructible`: suppose $X$ Noetherian and $n\ne0$, let $C$ be a complex whose cohomology sheaves are all constructible torsion and $b$ an integer; then all cohomology sheaves of the mapping cone of `topSingleMap C b` (a morphism to $C$ from a sheaf placed in degree $b$, defined in another bundle) are constructible torsion.
--
--   **Formalization Note.** $X$ is in universe $0$. The first two statements carry no hypothesis on $X$ or $n$. A local instance provides binary biproducts in the category of sheaves of $\mathbb Z/n$-modules. The file also declares the local instance `coneConstructibleBinaryBiproducts`, not named above.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.AB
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
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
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
import Mathlib.CategoryTheory.Abelian.Transfer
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.Flat.Basic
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
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_63.hex_f5.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartFlatOperations
import Definitions.hex_6b.hex_71.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopGenerators
import Definitions.hex_21.hex_27.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTopProducer
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_e4.hex_54.Thm_WeilConjectures_CurveTrace_ResolutionChart_constructible_fiveTerm
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients HomologicalComplex CochainComplex Pretriangulated

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.coneConstructibleBinaryBiproducts : HasBinaryBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) := Abelian.hasBinaryBiproducts


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientTriangle_third_constructible (T : Triangle (DerivedCategory (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)))
    (hT : T ∈ distTriang _)
    (h₁ : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) i).obj T.obj₁)))
    (h₂ : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) i).obj T.obj₂))) (i : ℤ) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) i).obj T.obj₃)) := by
  let a := (DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) i).map T.mor₁
  let b := (DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) i).map T.mor₂
  let c := DerivedCategory.HomologySequence.δ T i (i + 1) rfl
  let d := (DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (i + 1)).map T.mor₁
  let S₀ := ShortComplex.mk a b (by
    dsimp only [a, b]
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero])
  let S₁ := ShortComplex.mk b c (DerivedCategory.HomologySequence.comp_δ T hT i (i + 1) rfl)
  let S₂ := ShortComplex.mk c d (DerivedCategory.HomologySequence.δ_comp T hT i (i + 1) rfl)
  have hS₀ : S₀.Exact := DerivedCategory.HomologySequence.exact₂ T hT i
  have hS₁ : S₁.Exact := DerivedCategory.HomologySequence.exact₃ T hT i (i + 1) rfl
  have hS₂ : S₂.Exact := DerivedCategory.HomologySequence.exact₁ T hT i (i + 1) rfl
  let J := WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n
  exact WeilConjectures.CurveTrace.ResolutionChart.constructible_fiveTerm (J.map a) (J.map b) (J.map c) (J.map d)
    (S₀.map J).zero (S₁.map J).zero (S₂.map J).zero
    (hS₀.map J) (hS₁.map J) (hS₂.map J)
    (h₁ i) (h₂ i) (h₁ (i + 1)) (h₂ (i + 1))


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.coefficientCone_homology_constructible
    (C D : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (f : C ⟶ D)
    (hC : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology i)))
    (hD : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (D.homology i))) (i : ℤ) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((mappingCone f).homology i)) := by
  let T := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have hT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
  have h₁ (j : ℤ) : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) j).obj T.obj₁)) :=
    (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
      ((DerivedCategory.homologyFunctorFactors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) j).app C))).mpr (hC j)
  have h₂ (j : ℤ) : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj
      ((DerivedCategory.homologyFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) j).obj T.obj₂)) :=
    (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
      ((DerivedCategory.homologyFunctorFactors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) j).app D))).mpr (hD j)
  exact (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
    ((DerivedCategory.homologyFunctorFactors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) i).app (mappingCone f)))).mp
      (WeilConjectures.CurveTrace.ResolutionChart.coefficientTriangle_third_constructible T hT h₁ h₂ i)


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.topCone_homology_constructible [IsNoetherian X] [NeZero n]
    (C : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (b : ℤ)
    (hH : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology b)))
    (hC : ∀ i, FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (C.homology i))) (i : ℤ) :
    FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj ((mappingCone (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH)).homology i)) := by
  let S := (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) b).obj (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH)
  have hS (j : ℤ) : FiniteFields.Etale.IsConstructibleTorsion ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).obj (S.homology j)) := by
    by_cases hj : j = b
    · subst j
      exact (FiniteFields.Etale.isConstructibleTorsion_iso ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapIso
        (singleObjHomologySelfIso (ComplexShape.up ℤ) b (WeilConjectures.CurveTrace.ResolutionChart.topSource C b hH)))).mpr
          (WeilConjectures.CurveTrace.ResolutionChart.topSource_constructible C b hH)
    · exact WeilConjectures.CurveTrace.ResolutionChart.coefficientConstructible_of_isZero (isZero_single_obj_homology _ _ _ _ hj)
  exact WeilConjectures.CurveTrace.ResolutionChart.coefficientCone_homology_constructible S C (WeilConjectures.CurveTrace.ResolutionChart.topSingleMap C b hH) hS hC i

end WeilConjectures.CurveTrace.ResolutionChart

end


