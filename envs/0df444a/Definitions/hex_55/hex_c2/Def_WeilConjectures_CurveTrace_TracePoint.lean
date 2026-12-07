-- Prove2me | Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
-- name    : WeilConjectures_CurveTrace_TracePoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:28.741415+00:00
-- url     : https://prove2.me/theorems/55c26985-29fe-5027-84ac-9babdb3dac36
-- title:
--   Constant coefficients at a point: pullback of the constant sheaf to the spectrum of a field, and geometric points of a finite field
-- statement:
--   Let $n\neq0$ be a natural number. Sheaves are sheaves of $\mathbb Z/n$-modules on small étale sites, and $\underline{\mathbb Z/n}_X$ is the constant sheaf (`constSheaf n X`).
--
--   - `shriekPullTerm`: for a finite field $\kappa$, a finite morphism $c\colon X\to\operatorname{Spec}\kappa$, an open immersion $j\colon U\to X$ and a sheaf $Z$ on $U$, the sheaf on $X_{\bar\kappa}$ obtained by pulling $Z$ back to $U_{\bar\kappa}$ and extending by zero (an abbreviation).
--   - `levelModule`: the $\mathbb Z/n$-module $\mathbb Z/n$, in universe $1$ (an abbreviation).
--   - `pointConstComplex`: the complex with $\underline{\mathbb Z/n}_X$ in degree $0$ (an abbreviation).
--   - `pointConstModel`: for a field $\kappa'$, the complex of $\mathbb Z/n$-modules of global sections over $(\operatorname{Spec}\kappa')_{\bar\kappa'}$ of the extended pullback of that complex for $X=U=\operatorname{Spec}\kappa'$ (an abbreviation).
--   - `pointConstSheafIso`: for a morphism $x\colon\operatorname{Spec}\kappa'\to U$, the isomorphism $x^*\underline{\mathbb Z/n}_U\cong\underline{\mathbb Z/n}_{\operatorname{Spec}\kappa'}$. The hypothesis $n\neq0$ is not required here.
--   - `pointConstPlusIso`: the corresponding isomorphism in the bounded-below derived category, between the pullback of the constant object and the class of the complex with the constant sheaf in degree $0$.
--   - `fibPt_point_subsingleton`, `fibPt_point_nonempty`: for a finite field $\kappa'$, the scheme $(\operatorname{Spec}\kappa')_{\bar\kappa'}$ has exactly one point over $\operatorname{Spec}\bar\kappa'$ (at most one, and at least one).
--   - `sectionsIsoLinearEquiv`: an isomorphism of abelian sheaves killed by $n$ induces a $\mathbb Z/n$-linear isomorphism of their modules of global sections. The hypothesis $n\neq0$ is not required here.
--
--   **Formalization Note.** Schemes and fields are in universe $0$. The file contains no trace statement. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[NeZero n]` is not a hypothesis of `shriekPullTerm`, `levelModule`, `pointConstComplex`, `pointConstModel`, `pointConstSheafIso`, `pointConstPlusIso`, `sectionsIsoLinearEquiv`; `[Finite κ]` is not a hypothesis of `shriekPullTerm`; `[CharP κ p]` is not a hypothesis of `shriekPullTerm`; `[IsFinite c]` is not a hypothesis of `shriekPullTerm`.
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
import Mathlib.Algebra.Exact.Basic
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
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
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
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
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
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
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
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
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
import Mathlib.Tactic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_85.hex_1d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeSections
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_a4.hex_53.Def_WeilConjectures_TraceFormula_GlueConst
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius
  FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

section ClaudePointStrict

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) [IsFinite c] (j : U ⟶ X) [IsOpenImmersion j]


abbrev _root_.WeilConjectures.CurveTrace.Trace.shriekPullTerm (Z : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves U n) : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.Etale.geom c) n :=
  (WeilConjectures.CurveTrace.CoefficientComplex.nativeShriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) n).obj
    ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).obj Z)

end ClaudePointStrict

section ClaudeSectionIso

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeSectionIso

section ClaudeLevelConst

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end ClaudeLevelConst

section ClaudePointConst

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false


abbrev _root_.WeilConjectures.CurveTrace.Trace.levelModule : ModuleCat.{1} (ZMod n) := ModuleCat.of (ZMod n) (ULift.{1} (ZMod n))


abbrev _root_.WeilConjectures.CurveTrace.Trace.pointConstComplex (X : Scheme.{0}) : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ :=
  (CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) 0).obj (WeilConjectures.CurveTrace.Trace.constSheaf n X)


abbrev _root_.WeilConjectures.CurveTrace.Trace.pointConstModel (κ' : Type) [Field κ'] : CochainComplex (ModuleCat.{1} (ZMod n)) ℤ :=
  ((WeilConjectures.CurveTrace.CoefficientComplex.nativeSections (WeilConjectures.Etale.geom (𝟙 (Spec (.of κ')))) n).mapCochainComplexPlus.obj
    (WeilConjectures.CurveTrace.Trace.shriekPullPlus n (𝟙 (Spec (.of κ'))) (𝟙 (Spec (.of κ'))) (WeilConjectures.CurveTrace.Trace.pointConstComplex n (Spec (.of κ')))
      0)).obj

omit [NeZero n] in

def _root_.WeilConjectures.CurveTrace.Trace.pointConstSheafIso {κ' : Type} [Field κ'] {U : Scheme.{0}} (x : Spec (.of κ') ⟶ U) :
    (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n x).obj (WeilConjectures.CurveTrace.Trace.constSheaf n U) ≅ WeilConjectures.CurveTrace.Trace.constSheaf n (Spec (.of κ')) :=
  (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (Spec (.of κ')) n).preimageIso
    ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n x).app (WeilConjectures.CurveTrace.Trace.constSheaf n U) ≪≫
      (FiniteFields.Etale.smallEtalePullback x).mapIso (WeilConjectures.TraceFormula.Glue.levelC0 n) ≪≫ WeilConjectures.Etale.constIso x (WeilConjectures.TraceFormula.Glue.levelGroup n) ≪≫
      (WeilConjectures.TraceFormula.Glue.levelC0 n).symm)


def _root_.WeilConjectures.CurveTrace.Trace.pointConstPlusIso {κ' : Type} [Field κ'] {U : Scheme.{0}} (x : Spec (.of κ') ⟶ U) :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n x)).obj (WeilConjectures.CurveTrace.Trace.constPlus n U) ≅
      WeilConjectures.CurveTrace.Trace.plusOf n ((CochainComplex.singleFunctor (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (Spec (.of κ')) n) 0).obj
        (WeilConjectures.CurveTrace.Trace.constSheaf n (Spec (.of κ')))) 0 :=
  WeilConjectures.CurveTrace.Trace.pullbackPlusSingleIso n x (WeilConjectures.CurveTrace.Trace.constSheaf n U) ≪≫
    ((DerivedCategory.Plus.singleFunctors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (Spec (.of κ')) n)).functor 0).mapIso
      (WeilConjectures.CurveTrace.Trace.pointConstSheafIso n x) ≪≫
    WeilConjectures.CurveTrace.Trace.singlePlusIsoPlusOf n (WeilConjectures.CurveTrace.Trace.constSheaf n (Spec (.of κ')))


theorem _root_.WeilConjectures.CurveTrace.Trace.fibPt_point_subsingleton (κ' : Type) [Field κ'] [Finite κ'] :
    Subsingleton (WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) (𝟙 (Spec (.of (AlgebraicClosure κ'))))) := by
  have key : ∀ t : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) (𝟙 (Spec (.of (AlgebraicClosure κ')))),
      t.val ≫ pullback.fst (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') = WeilConjectures.Etale.toBase κ' := by
    intro t
    calc t.val ≫ pullback.fst (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') =
          t.val ≫ (pullback.fst (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') ≫ 𝟙 _) := by
            rw [Category.comp_id]
      _ = t.val ≫ (pullback.snd (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') ≫ WeilConjectures.Etale.toBase κ') := by
            rw [pullback.condition]
      _ = (t.val ≫ pullback.snd (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ')) ≫ WeilConjectures.Etale.toBase κ' :=
            (Category.assoc _ _ _).symm
      _ = WeilConjectures.Etale.toBase κ' := by
            rw [show t.val ≫ pullback.snd (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') = 𝟙 _ from t.property,
              Category.id_comp]
  refine ⟨fun t₁ t₂ => Subtype.ext ?_⟩
  refine pullback.hom_ext ((key t₁).trans (key t₂).symm) ?_
  exact (show t₁.val ≫ pullback.snd (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') = 𝟙 _ from t₁.property).trans
    (show t₂.val ≫ pullback.snd (𝟙 (Spec (.of κ'))) (WeilConjectures.Etale.toBase κ') = 𝟙 _ from t₂.property).symm


theorem _root_.WeilConjectures.CurveTrace.Trace.fibPt_point_nonempty (κ' : Type) [Field κ'] [Finite κ'] :
    Nonempty (WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) (𝟙 (Spec (.of (AlgebraicClosure κ'))))) :=
  ⟨(Subtype.mk (pullback.lift (WeilConjectures.Etale.toBase κ') (𝟙 _) (by rw [Category.comp_id, Category.id_comp]))
      (pullback.lift_snd _ _ _) :
    WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (Spec (.of κ')))) (𝟙 (Spec (.of (AlgebraicClosure κ')))))⟩

end ClaudePointConst

section ClaudeConj

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

omit [NeZero n] in

def _root_.WeilConjectures.CurveTrace.Trace.sectionsIsoLinearEquiv {Z : Scheme.{0}} {F F' : FiniteFields.Etale.SmallEtaleAbelianSheaf Z} (hF : n • 𝟙 F = 0)
    (hF' : n • 𝟙 F' = 0) (u : F ≅ F') :
    WeilConjectures.CurveTrace.finitePointSectionsModule F n hF ≃ₗ[ZMod n] WeilConjectures.CurveTrace.finitePointSectionsModule F' n hF' :=
  let a₀ : WeilConjectures.CurveTrace.finitePointSectionsModule F n hF ≃+ WeilConjectures.CurveTrace.finitePointSectionsModule F' n hF' :=
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapIso u).addCommGroupIsoToAddEquiv
  { toAddEquiv := a₀, map_smul' := ZMod.map_smul a₀.toAddMonoidHom }

end ClaudeConj

end WeilConjectures.CurveTrace.Trace

end


