-- Prove2me | Definitions.hex_70.hex_84.Def_WeilConjectures_CurveTrace_TwistRootComponentCoconeIso
-- name    : WeilConjectures_CurveTrace_TwistRootComponentCoconeIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:15:07.891068+00:00
-- url     : https://prove2.me/theorems/70843653-d68f-5f01-9883-87f46d806a29
-- title:
--   Frame cover of an open of a curve over a finite field, under the hypotheses stated below: each geometric component is the complement of the boundary in its chosen compactification
-- statement:
--   Let $k$ be a finite field with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $U$ an open of $X$, $L$ an abelian sheaf on the small étale site of $U$, $M$ a finite abelian group, $R$ a finite frame cover of $L$ with values in $M$, and $G$ the group of additive automorphisms of $M$. Suppose $c$ proper, smooth of relative dimension $1$ and geometrically integral. Let $P'=P\times_UU_{\bar k}$ be the geometric frame cover (`frameTotal`), $\bar\jmath\colon U_{\bar k}\to X_{\bar k}$ the inclusion (`openInclusion`), $s$ a connected component of the base change of the total space, with index `componentIndex c U R s` among the pieces of $P'$, and $(C,d,j,f)$ the chosen compactification `componentCompactification c U R s`.
--
--   - `Twist.pieceToCompact`: the morphism from the piece of $P'$ of that index to $C$, composed of `pieceComponentIso` and $j$ (an abbreviation).
--   - `Twist.pieceToCompact_square`: `pieceToCompact` followed by $f\colon C\to X_{\bar k}$ equals the map `componentToOpen` from the piece to $U_{\bar k}$ followed by $\bar\jmath$.
--   - `Twist.pieceToCompact_isPullback`: the square formed by `componentToOpen`, `pieceToCompact`, $\bar\jmath$ and $f$ is cartesian.
--   - `Twist.openBoundary`: the inclusion into $X_{\bar k}$ of the closed subscheme defined by `mixedBoundaryIdeal` of $\bar\jmath$ (an abbreviation).
--   - `Twist.openBoundary_range`: its image is the complement of the image of $\bar\jmath$.
--   - `Twist.openBoundary_isEmpty`: the fibre product of $\bar\jmath$ and `openBoundary` is empty. Registered as an instance.
--   - `Twist.openBoundary_cover`: every point of $X_{\bar k}$ is in the image of $\bar\jmath$ or in the image of `openBoundary`.
--   - `Twist.componentBoundary`: the inclusion into $C$ of the closed subscheme defined by `mixedBoundaryIdeal j` (an abbreviation).
--   - `Twist.pieceComplIso`, `Twist.pieceComplIso_fac`: the isomorphism between the piece and the open complement of `componentBoundary` in $C$; followed by the inclusion of that open complement it is `pieceToCompact`.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ and $M$ in `Type`. The four declarations on `openBoundary` hold for a field $k$ and an arbitrary morphism $c$; two of them omit the other hypotheses explicitly. The file also declares a prime $p$ and the characteristic of $k$ as variables that no declaration uses. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `openBoundary`, `openBoundary_range`, `openBoundary_isEmpty`, `openBoundary_cover`; `[SmoothOfRelativeDimension 1 c]` is not a hypothesis of `openBoundary`, `openBoundary_range`, `openBoundary_isEmpty`, `openBoundary_cover`; `[IsProper c]` is not a hypothesis of `openBoundary`, `openBoundary_range`, `openBoundary_isEmpty`, `openBoundary_cover`; `[GeometricallyIntegral c]` is not a hypothesis of `openBoundary`, `openBoundary_range`, `openBoundary_isEmpty`, `openBoundary_cover`; `[CharP k p]` is a hypothesis of no declaration of the file.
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
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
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
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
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
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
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
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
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
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Kaehler.Basic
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
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_f3.hex_83.Def_WeilConjectures_CurveTrace_LccCurveCartesian
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_5c.hex_e1.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonActions
import Definitions.hex_16.hex_82.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonSource
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
import Definitions.hex_0b.hex_66.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsCompactModels
import Definitions.hex_81.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsFrameNativeCoproduct
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_17.hex_25.Def_WeilConjectures_CurveTrace_TwistRootComponentCompactification
import Definitions.hex_09.hex_f2.Def_WeilConjectures_CurveTrace_TwistRootComponentPiece
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Coproduct.isNoetherianFrameTotalCompactModels
attribute [local instance] WeilConjectures.CurveTrace.Twist.blocksNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceFrameNoetherian
attribute [local instance] WeilConjectures.CurveTrace.Twist.pieceGeomNoetherian

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.ParallelComponents

open WeilConjectures.CurveTrace.ParallelComponents.Comparison

open WeilConjectures.CurveTrace.ParallelComponents.Coproduct (Index piece inclusion componentToOpen
  frameComponentNative nativeFunctor)

open WeilConjectures.CurveTrace.ProperCurveConstant

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyIntegral c] (U : X.Opens)
  {L : FiniteFields.Etale.SmallEtaleAbelianSheaf U.toScheme} {M : Type} [AddCommGroup M] [Finite M]
  (R : WeilConjectures.CurveTrace.FiniteFrameCover L M) (p : ℕ) [Fact p.Prime] [CharP k p]

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable (s : _root_.ConnectedComponents (WeilConjectures.Etale.geom (WeilConjectures.CurveTrace.ParallelComponents.frameStructure (U.ι ≫ c) R)))


abbrev _root_.WeilConjectures.CurveTrace.Twist.pieceToCompact : (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)).toScheme ⟶
    (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).C :=
  (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).hom ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j

theorem _root_.WeilConjectures.CurveTrace.Twist.pieceToCompact_square :
    WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s ≫ (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f =
      WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s) ≫ WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)) := by
  rw [Category.assoc, (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).hjf]
  simp only [WeilConjectures.CurveTrace.Twist.componentOpenToOpen, Category.assoc, Iso.hom_inv_id_assoc]

theorem _root_.WeilConjectures.CurveTrace.Twist.pieceToCompact_isPullback :
    IsPullback (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.componentToOpen c U R (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)) (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s)
      (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).f :=
  WeilConjectures.CurveTrace.CurveExtension.compactified_isPullback _ _ _ _ (WeilConjectures.CurveTrace.Twist.pieceToCompact_square c U R s)


abbrev _root_.WeilConjectures.CurveTrace.Twist.openBoundary := (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))).subschemeι

omit [Finite k] [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c] in
theorem _root_.WeilConjectures.CurveTrace.Twist.openBoundary_range :
    Set.range (WeilConjectures.CurveTrace.Twist.openBoundary c U) = (Set.range (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))))ᶜ := by
  rw [Scheme.IdealSheafData.range_subschemeι, WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

instance _root_.WeilConjectures.CurveTrace.Twist.openBoundary_isEmpty :
    IsEmpty ↥(pullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.Twist.openBoundary c U)) := ⟨fun w => by
  have h := (WeilConjectures.CurveTrace.Twist.openBoundary_range c U) ▸ Set.mem_range_self (f := WeilConjectures.CurveTrace.Twist.openBoundary c U)
    (pullback.snd _ (WeilConjectures.CurveTrace.Twist.openBoundary c U) w)
  exact h ⟨pullback.fst _ (WeilConjectures.CurveTrace.Twist.openBoundary c U) w, congrArg
    (fun m : pullback (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) (WeilConjectures.CurveTrace.Twist.openBoundary c U) ⟶ WeilConjectures.Etale.geom c => m w)
    pullback.condition⟩⟩

omit [Finite k] [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c] in
theorem _root_.WeilConjectures.CurveTrace.Twist.openBoundary_cover (x : WeilConjectures.Etale.geom c) :
    x ∈ Set.range (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k))) ∨ x ∈ Set.range (WeilConjectures.CurveTrace.Twist.openBoundary c U) := by
  by_cases h : x ∈ Set.range (WeilConjectures.CurveTrace.ParallelComponents.Comparison.openInclusion U.ι (pullback.fst c (WeilConjectures.Etale.toBase k)))
  · exact Or.inl h
  · exact Or.inr ((WeilConjectures.CurveTrace.Twist.openBoundary_range c U).symm ▸ h)


abbrev _root_.WeilConjectures.CurveTrace.Twist.componentBoundary := (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j).subschemeι


def _root_.WeilConjectures.CurveTrace.Twist.pieceComplIso : (WeilConjectures.CurveTrace.ParallelComponents.Coproduct.piece (WeilConjectures.CurveTrace.ParallelComponents.Comparison.frameTotal c U R) (WeilConjectures.CurveTrace.Twist.componentIndex c U R s)).toScheme ≅
    (WeilConjectures.Etale.openCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s) (WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s)) (by
    rw [Scheme.Opens.range_ι]
    change _ = (Set.range (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s))ᶜ
    rw [Scheme.IdealSheafData.range_subschemeι, WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    change _ = ((Set.range (WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j)ᶜ)ᶜ
    rw [compl_compl]
    change Set.range ((WeilConjectures.CurveTrace.Twist.componentCompactification c U R s).j ∘ (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).hom) = _
    have hsur : Function.Surjective (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s).hom :=
      (Scheme.homeoOfIso (WeilConjectures.CurveTrace.Twist.pieceComponentIso c U R s)).surjective
    rw [Set.range_comp, hsur.range_eq, Set.image_univ])

theorem _root_.WeilConjectures.CurveTrace.Twist.pieceComplIso_fac :
    (WeilConjectures.CurveTrace.Twist.pieceComplIso c U R s).hom ≫ WeilConjectures.Etale.jCompl (WeilConjectures.CurveTrace.Twist.componentBoundary c U R s) = WeilConjectures.CurveTrace.Twist.pieceToCompact c U R s :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end WeilConjectures.CurveTrace.Twist

end


