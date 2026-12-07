-- Prove2me | Definitions.hex_27.hex_38.Def_WeilConjectures_CurveTrace_TraceCurveNativeSections
-- name    : WeilConjectures_CurveTrace_TraceCurveNativeSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:08:05.435488+00:00
-- url     : https://prove2.me/theorems/2738ee2b-4102-5fef-8902-c3402af0d2f6
-- title:
--   Frame cover of an open of a smooth proper curve over a finite field: sections of the resolution of a sheaf of equivariant homomorphisms map quasi-isomorphically to a tensor model
-- statement:
--   First part. Let $X$ be a scheme, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma$, and $A$ an abelian sheaf with $G$-action on the small étale site of $X$ with $n\cdot\mathrm{id}_A=0$. The complex `FiniteHom.Native.resolution σ A n hA` is the resolution complex of the sheaf of additive equivariant maps $\mathcal Hom_G(M,A)$, as a complex of sheaves of $\mathbb Z/n$-modules.
--
--   - `FiniteHom.Native.sectionsComplex`: the complex of $\mathbb Z/n$-modules of global sections of this resolution (an abbreviation).
--   - `FiniteHom.Native.sectionsForgetIso`: the isomorphism between its underlying complex of abelian groups and `FiniteHom.globalHomSections σ A`, the complex of global sections of the resolution of $\mathcal Hom_G(M,A)$ as abelian sheaves.
--
--   Second part. Let $\kappa$ be a field, $c\colon X\to\operatorname{Spec}\kappa$ a morphism, $U$ an open of $X$, $L$ an abelian sheaf on $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, $n$ a natural number, $\Lambda$ the group algebra over $\mathbb Z/n$ of the group of additive automorphisms of $M$, and $Q$ a finite $\Lambda$-module.
--
--   - `Trace.Curve.frameSections`: `sectionsComplex` for the action of that group on $Q$ and for the pullback to $X_{\bar\kappa}$ of the extension by zero to $X$ of the regular sheaf of the cover with coefficients $\mathbb Z/n$ (an abbreviation).
--
--   Suppose moreover that $\kappa$ is finite, $c$ is proper, smooth of relative dimension $1$ and geometrically integral, and $n\ne0$ is nonzero in $\kappa$.
--
--   - `Trace.Curve.frameSectionsTensorAbMap`: the morphism of complexes of abelian groups from the complex underlying `frameSections` to the complex underlying `descendedTensorModel c U R n hn Q`, composed of `sectionsForgetIso`, `FiniteHom.globalModuleHomIso`, the map induced on $\operatorname{Hom}_\Lambda(Q,-)$ by the inverse of the homotopy equivalence `descendedPerfectEquiv`, and the inverse of `descendedTensorHomIso`.
--   - `Trace.Curve.frameSectionsTensorAbMap_quasiIso`: it is a quasi-isomorphism. Registered as an instance.
--   - `Trace.Curve.frameSectionsTensorMap`: the same morphism as a morphism of complexes of $\mathbb Z/n$-modules (`zmodComplexMapLift`).
--   - `Trace.Curve.frameSectionsTensorMap_quasiIso`: it is a quasi-isomorphism. Registered as an instance.
--
--   **Formalization Note.** Schemes are in universe $0$, the fields, $G$ and $M$ in `Type`, $Q$ in universe $0$. In the first part the file also declares the finiteness of $(\mathbb Z/n)[G]$ and an injectivity hypothesis on stalks as variables; no declaration of this bundle carries them. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(hA : n • 𝟙 A.V = 0)` is not a hypothesis of `frameSections`, `frameSectionsTensorAbMap`, `frameSectionsTensorAbMap_quasiIso`, `frameSectionsTensorMap`, `frameSectionsTensorMap_quasiIso`; `[Finite (MonoidAlgebra (ZMod n) G)]` is not a hypothesis of `frameSections`, `frameSectionsTensorAbMap`, `frameSectionsTensorAbMap_quasiIso`, `frameSectionsTensorMap`, `frameSectionsTensorMap_quasiIso`; `(hi : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n A.V hA A.ρ))` is not a hypothesis of `frameSections`, `frameSectionsTensorAbMap`, `frameSectionsTensorAbMap_quasiIso`, `frameSectionsTensorMap`, `frameSectionsTensorMap_quasiIso`; `[Finite κ]` is not a hypothesis of `frameSections`; `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `frameSections`; `[IsProper c]` is not a hypothesis of `frameSections`; `[GeometricallyIntegral c]` is not a hypothesis of `frameSections`; `[NeZero n]` is not a hypothesis of `frameSections`; `(hn : (n : κ) ≠ 0)` is not a hypothesis of `frameSections`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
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
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.Equiv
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
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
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
import Mathlib.RingTheory.Finiteness.Prod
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
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_6b.hex_b0.Def_WeilConjectures_CurveTrace_LccFrameCoefficients
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
import Definitions.hex_82.hex_67.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameModel
import Definitions.hex_04.hex_73.Def_WeilConjectures_CurveTrace_PerfectDescendedHom
import Definitions.hex_5b.hex_32.Def_WeilConjectures_CurveTrace_PerfectDescendedTensor
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_0a.hex_2c.Def_WeilConjectures_CurveTrace_PerfectFiniteHomModules
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_38.hex_c2.Def_WeilConjectures_CurveTrace_PerfectFrameFibreModules
import Definitions.hex_59.hex_cb.Def_WeilConjectures_CurveTrace_PerfectFrameShriekFibres
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_6a.hex_58.Def_WeilConjectures_CurveTrace_PerfectGlobalModuleHomComparison
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_55.hex_1f.Def_WeilConjectures_CurveTrace_PerfectModuleHomFunctor
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_c6.hex_40.Def_WeilConjectures_CurveTrace_PerfectZModComplexMapLift
import Definitions.hex_9e.hex_9d.Def_WeilConjectures_CurveTrace_TraceCurveNativeResolution
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom.Native

open CoefficientComplex CoefficientComplex.Coefficients

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


abbrev _root_.WeilConjectures.CurveTrace.FiniteHom.Native.sectionsComplex : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections X n).mapHomologicalComplex (.up ℤ)).obj (WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA)


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.sectionsForgetIso :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (.up ℤ)).obj
      (WeilConjectures.CurveTrace.FiniteHom.Native.sectionsComplex σ A n hA) ≅ WeilConjectures.CurveTrace.FiniteHom.globalHomSections σ A :=
  (Functor.mapHomologicalComplexCompIso (WeilConjectures.CurveTrace.CoefficientComplex.nativeSectionsForgetToHomIso X n) (.up ℤ)).app
      (WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA) ≪≫
    ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (.up ℤ)).mapIso
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftComplexForgetIso X n (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionCat σ A n hA))

variable [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n A.V hA A.ρ))

end WeilConjectures.CurveTrace.FiniteHom.Native

namespace WeilConjectures.CurveTrace.Trace.Curve

open CoefficientComplex CoefficientComplex.Coefficients

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Field κ] [Finite κ]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of κ))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : WeilConjectures.CurveTrace.FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : κ) ≠ 0)
  (Q : ModuleCat.{0} (WeilConjectures.CurveTrace.FrameFibreModule.algebra R n)) [Finite Q]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves


abbrev _root_.WeilConjectures.CurveTrace.Trace.Curve.frameSections := WeilConjectures.CurveTrace.FiniteHom.Native.sectionsComplex
  (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q) (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
  (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
    (WeilConjectures.CurveTrace.FrameShriek.killed U R n))


def _root_.WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorAbMap :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (.up ℤ)).obj
      (WeilConjectures.CurveTrace.Trace.Curve.frameSections c U R n Q) ⟶
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (.up ℤ)).obj
      (WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn Q) :=
  (WeilConjectures.CurveTrace.FiniteHom.Native.sectionsForgetIso (WeilConjectures.CurveTrace.FiniteHom.moduleAction n (WeilConjectures.CurveTrace.FrameCover.Group M) Q)
      (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n))).hom ≫
    (WeilConjectures.CurveTrace.FiniteHom.globalModuleHomIso (WeilConjectures.CurveTrace.FrameShriek.descendedRegularAction c U R n) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c (WeilConjectures.CurveTrace.FrameShriek.coefficients U R n) n
        (WeilConjectures.CurveTrace.FrameShriek.killed U R n)) Q).hom ≫
    ((WeilConjectures.CurveTrace.moduleLinearHom Q).mapHomologicalComplex (.up ℤ)).map
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn).inv ≫
    (WeilConjectures.CurveTrace.FrameShriek.descendedTensorHomIso c U R n hn Q).inv


instance _root_.WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorAbMap_quasiIso : QuasiIso (WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorAbMap c U R n hn Q) := by
  haveI : QuasiIso (((WeilConjectures.CurveTrace.moduleLinearHom Q).mapHomologicalComplex (.up ℤ)).map
      (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn).inv) :=
    ((WeilConjectures.CurveTrace.moduleLinearHom Q).mapHomotopyEquiv (WeilConjectures.CurveTrace.FrameShriek.descendedPerfectEquiv c U R n hn)).quasiIso_inv
  unfold WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorAbMap
  infer_instance


def _root_.WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorMap : WeilConjectures.CurveTrace.Trace.Curve.frameSections c U R n Q ⟶
    WeilConjectures.CurveTrace.FrameShriek.descendedTensorModel c U R n hn Q :=
  WeilConjectures.CurveTrace.zmodComplexMapLift n (WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorAbMap c U R n hn Q)

instance _root_.WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorMap_quasiIso : QuasiIso (WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorMap c U R n hn Q) := by
  unfold WeilConjectures.CurveTrace.Trace.Curve.frameSectionsTensorMap
  infer_instance

end WeilConjectures.CurveTrace.Trace.Curve

end


