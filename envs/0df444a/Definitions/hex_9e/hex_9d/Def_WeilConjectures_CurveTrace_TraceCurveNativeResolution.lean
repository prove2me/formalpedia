-- Prove2me | Definitions.hex_9e.hex_9d.Def_WeilConjectures_CurveTrace_TraceCurveNativeResolution
-- name    : WeilConjectures_CurveTrace_TraceCurveNativeResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:11.778885+00:00
-- url     : https://prove2.me/theorems/9e9dcb2b-16b6-512b-a564-5d5566d4e1ba
-- title:
--   The resolution of a sheaf of equivariant homomorphisms, as a complex of sheaves of $\mathbb Z/n$-modules
-- statement:
--   Let $X$ be a scheme, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma$, and $A$ an abelian sheaf on the small étale site of $X$ with $G$-action and $n\cdot\mathrm{id}_A=0$. Write $\mathcal H=\mathcal Hom_G(M,A)$ for the sheaf of additive equivariant maps and $\mathcal H^\bullet$ for the complex obtained by applying $\mathcal Hom_G(M,-)$ to the normalized Godement resolution of $A$, extended by zero to degrees in $\mathbb Z$.
--
--   - `coefficient_killed`, `resolution_term_killed`, `extended_resolution_term_killed`: $\mathcal H$ and every term of $\mathcal H^\bullet$ are killed by $n$.
--   - `resolutionCat`: $\mathcal H^\bullet$ as an object of the category of complexes of sheaves killed by $n$.
--   - `coefficient`: $\mathcal H$ as a sheaf of $\mathbb Z/n$-modules.
--   - `resolution`: $\mathcal H^\bullet$ as a complex of sheaves of $\mathbb Z/n$-modules.
--   - `resolution_strictlyGE`: this complex is zero in negative degrees. Registered as an instance.
--   - `resolutionPlus`: the same complex as a bounded-below complex.
--   - `augmentationAb`: the augmentation $\mathcal H[0]\to\mathcal H^\bullet$ on underlying complexes of abelian sheaves.
--   - `augmentation`: the augmentation as a morphism of bounded-below complexes of sheaves of $\mathbb Z/n$-modules.
--
--   All these declarations are in the namespace `FiniteHom.Native`.
--
--   **Formalization Note.** Schemes, $G$, $M$ are in universe $0$. The file does not state that the augmentation is a quasi-isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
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
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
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
import Mathlib.LinearAlgebra.TensorProduct.Associator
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_29.hex_2b.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplex
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.FiniteHom.Native

open WeilConjectures.CurveTrace

open CoefficientComplex CoefficientComplex.Coefficients

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0)

include hA

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.coefficient_killed : n • 𝟙 ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) = 0 :=
  WeilConjectures.CurveTrace.FiniteHom.killed σ n A hA


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.resolution_term_killed (q : ℕ) : n • 𝟙 ((WeilConjectures.CurveTrace.FiniteHom.resolution σ A).X q) = 0 := by
  have hq : n • 𝟙 ((WeilConjectures.CurveTrace.FiniteHom.stage A q).V) = 0 :=
    WeilConjectures.CurveTrace.TorsionActions.mapKilled (WeilConjectures.CurveTrace.Godement.quotientIter X q) n A.V hA
  have hs : n • 𝟙 (((WeilConjectures.CurveTrace.Godement.step X).mapAction G).obj (WeilConjectures.CurveTrace.FiniteHom.stage A q)).V = 0 :=
    WeilConjectures.CurveTrace.Godement.nsmul_step X hq
  have ht := WeilConjectures.CurveTrace.FiniteHom.killed σ n (((WeilConjectures.CurveTrace.Godement.step X).mapAction G).obj (WeilConjectures.CurveTrace.FiniteHom.stage A q)) hs
  let e := (WeilConjectures.CurveTrace.FiniteHom.functor σ).mapIso (WeilConjectures.CurveTrace.FiniteHom.resolutionTermIso A q)
  rw [← cancel_mono e.hom, Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id e.hom, ← Preadditive.comp_nsmul, ht, comp_zero, zero_comp]


theorem _root_.WeilConjectures.CurveTrace.FiniteHom.Native.extended_resolution_term_killed (q : ℤ) :
    n • 𝟙 ((WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A).X q) = 0 := by
  cases q with
  | ofNat q =>
    let e := (WeilConjectures.CurveTrace.FiniteHom.resolution σ A).extendXIso ComplexShape.embeddingUpNat (by simp :
      ComplexShape.embeddingUpNat.f q = (q : ℤ))
    rw [← cancel_mono e.hom, Preadditive.nsmul_comp, Category.id_comp,
      ← Category.comp_id e.hom, ← Preadditive.comp_nsmul,
      WeilConjectures.CurveTrace.FiniteHom.Native.resolution_term_killed σ A n hA q, comp_zero, zero_comp]
  | negSucc q =>
    exact (CochainComplex.isZero_of_isStrictlyGE
      (WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A) 0 _ (by omega)).eq_of_src _ _


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.resolutionCat : WeilConjectures.CurveTrace.CoefficientComplex.Category X n :=
  ⟨WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A, by
    apply HomologicalComplex.Hom.ext
    funext q
    exact WeilConjectures.CurveTrace.FiniteHom.Native.extended_resolution_term_killed σ A n hA q⟩


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.coefficient : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n :=
  WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftSheaf X n ⟨(WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A, WeilConjectures.CurveTrace.FiniteHom.Native.coefficient_killed σ A n hA⟩


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.resolution : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ :=
  WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftComplex X n (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionCat σ A n hA)

instance _root_.WeilConjectures.CurveTrace.FiniteHom.Native.resolution_strictlyGE : (WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  have hz := CochainComplex.isZero_of_isStrictlyGE
    (WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A) 0 q hq
  rw [IsZero.iff_id_eq_zero]
  apply (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).map_injective
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact hz.eq_of_src _ _


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus : CochainComplex.Plus (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) :=
  ⟨WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA, 0, inferInstance⟩


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.augmentationAb :
    ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) 0).obj (WeilConjectures.CurveTrace.FiniteHom.Native.coefficient σ A n hA)) ⟶
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (WeilConjectures.CurveTrace.FiniteHom.Native.resolution σ A n hA) :=
  (HomologicalComplex.singleMapHomologicalComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n) (ComplexShape.up ℤ) 0).hom.app
      (WeilConjectures.CurveTrace.FiniteHom.Native.coefficient σ A n hA) ≫
    (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom ≫
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.liftComplexForgetIso X n (WeilConjectures.CurveTrace.FiniteHom.Native.resolutionCat σ A n hA)).inv


def _root_.WeilConjectures.CurveTrace.FiniteHom.Native.augmentation : WeilConjectures.CurveTrace.DerivedResolution.singlePlus (WeilConjectures.CurveTrace.FiniteHom.Native.coefficient σ A n hA) ⟶ WeilConjectures.CurveTrace.FiniteHom.Native.resolutionPlus σ A n hA :=
  ObjectProperty.homMk (((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor X n).mapHomologicalComplex (ComplexShape.up ℤ)).preimage
    (WeilConjectures.CurveTrace.FiniteHom.Native.augmentationAb σ A n hA))

end WeilConjectures.CurveTrace.FiniteHom.Native

end


