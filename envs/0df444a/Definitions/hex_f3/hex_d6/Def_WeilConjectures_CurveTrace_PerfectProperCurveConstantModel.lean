-- Prove2me | Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
-- name    : WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:33:25.248876+00:00
-- url     : https://prove2.me/theorems/f3d67f79-dcca-53a2-82cb-ebdfb34c8590
-- title:
--   For a smooth proper geometrically integral curve over a finite field, $\ell\ne p$: a complex of finite projective $\mathbb Z/\ell^m$-modules with free cohomology, isomorphic to its geometric $R\Gamma$
-- statement:
--   Let $k$ be a finite field of characteristic $p$, $c\colon X\to\operatorname{Spec}k$ a proper morphism, smooth of relative dimension $1$ and geometrically integral, $\ell\ne p$ a prime, $\nu$ a natural number and $\Lambda=\mathbb Z/\ell^{\nu+1}$. Let $X_{\bar k}$ be the base change of $X$ to the algebraic closure $\bar k$.
--
--   - `ProperCurveConstant.coefficientModule`: $\Lambda$ as a module over itself, in universe $1$ (an abbreviation).
--   - `ProperCurveConstant.coefficient_invertible`: the integer $\ell^{\nu+1}$ is nonzero in $\bar k$.
--   - `ProperCurveConstant.model`: the complex of $\Lambda$-modules `constantCurvePerfectComplex` attached to $X_{\bar k}\to\operatorname{Spec}\bar k$ and to the coefficient module $\Lambda$.
--   - `ProperCurveConstant.model_finite`, `model_moduleFinite`, `model_projective`: every term of `model` is a finite set, a finite $\Lambda$-module and a projective $\Lambda$-module. Registered as instances.
--   - `ProperCurveConstant.nativeIso`: an isomorphism, in the derived category of abelian groups, between the derived global sections of the constant sheaf $\Lambda$ on $X_{\bar k}$ and the class of the complex of abelian groups underlying `model`; it is `constantCurvePerfectDerivedIso`.
--   - `ProperCurveConstant.homology_free`, `homology_finite`: every cohomology module of `model` is a free and a finite $\Lambda$-module. Registered as instances.
--
--   **Formalization Note.** $k$ is in `Type`, $X$ in universe $0$. The constant sheaf is `Etale.const (Etale.geom c) (Etale.Lam ℓ ν)` on the small étale site. The file does not state that `nativeIso` respects the $\Lambda$-module structures or any Frobenius action.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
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
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_7c.hex_0b.Def_WeilConjectures_CurveTrace_PerfectConstantCurveCohomology
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ProperCurveConstant

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) (ν : ℕ)

abbrev _root_.WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule : ModuleCat.{1} (ZMod (ℓ ^ (ν + 1))) :=
  ModuleCat.of (ZMod (ℓ ^ (ν + 1))) (ULift.{1} (ZMod (ℓ ^ (ν + 1))))

include hℓp in
theorem _root_.WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible : ((ℓ ^ (ν + 1) : ℕ) : AlgebraicClosure k) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ (WeilConjectures.Etale.natCast_ne_zero_algebraicClosure p hℓp)

def _root_.WeilConjectures.CurveTrace.ProperCurveConstant.model : CochainComplex (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) ℤ :=
  WeilConjectures.CurveTrace.constantCurvePerfectComplex (WeilConjectures.Etale.geomToSpec c) (ℓ ^ (ν + 1))
    (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)

instance _root_.WeilConjectures.CurveTrace.ProperCurveConstant.model_finite (q : ℤ) : Finite ((WeilConjectures.CurveTrace.ProperCurveConstant.model p c ℓ hℓp ν).X q) :=
  WeilConjectures.CurveTrace.constantCurvePerfect_finite (WeilConjectures.Etale.geomToSpec c) _ _ (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) q

instance _root_.WeilConjectures.CurveTrace.ProperCurveConstant.model_moduleFinite (q : ℤ) : Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.ProperCurveConstant.model p c ℓ hℓp ν).X q) :=
  Module.Finite.of_finite

instance _root_.WeilConjectures.CurveTrace.ProperCurveConstant.model_projective (q : ℤ) : Module.Projective (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.ProperCurveConstant.model p c ℓ hℓp ν).X q) :=
  WeilConjectures.CurveTrace.constantCurvePerfect_projective (WeilConjectures.Etale.geomToSpec c) _ _ (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) q

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

def _root_.WeilConjectures.CurveTrace.ProperCurveConstant.nativeIso : DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
    (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.Etale.const (WeilConjectures.Etale.geom c) (WeilConjectures.Etale.Lam ℓ ν))))) ≅
  DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod (ℓ ^ (ν + 1)))) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.ProperCurveConstant.model p c ℓ hℓp ν)) :=
  WeilConjectures.CurveTrace.constantCurvePerfectDerivedIso (WeilConjectures.Etale.geomToSpec c) _ _ (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)

instance _root_.WeilConjectures.CurveTrace.ProperCurveConstant.homology_free (q : ℤ) : Module.Free (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.ProperCurveConstant.model p c ℓ hℓp ν).homology q) :=
  WeilConjectures.CurveTrace.constantCurveModel_homology_free p c ℓ hℓp ν _ (WeilConjectures.CurveTrace.ProperCurveConstant.nativeIso p c ℓ hℓp ν) q

instance _root_.WeilConjectures.CurveTrace.ProperCurveConstant.homology_finite (q : ℤ) : Module.Finite (ZMod (ℓ ^ (ν + 1))) ((WeilConjectures.CurveTrace.ProperCurveConstant.model p c ℓ hℓp ν).homology q) :=
  WeilConjectures.CurveTrace.constantCurveModel_homology_finite p c ℓ hℓp ν _ (WeilConjectures.CurveTrace.ProperCurveConstant.nativeIso p c ℓ hℓp ν) q

end WeilConjectures.CurveTrace.ProperCurveConstant

end


