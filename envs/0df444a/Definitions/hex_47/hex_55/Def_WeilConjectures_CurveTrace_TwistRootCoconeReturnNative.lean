-- Prove2me | Definitions.hex_47.hex_55.Def_WeilConjectures_CurveTrace_TwistRootCoconeReturnNative
-- name    : WeilConjectures_CurveTrace_TwistRootCoconeReturnNative
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T13:18:33.514615+00:00
-- url     : https://prove2.me/theorems/4755c9de-332d-55b9-81b9-251a6c8bd01a
-- title:
--   Under the hypotheses stated below, the map of an automorphism preserving an open on derived sections of the extension by zero of a constant sheaf corresponds to the endomorphism of the open complex
-- statement:
--   First part. Let $\mathcal A$ be an abelian category, $S$ a short complex of cochain complexes in $\mathcal A$ and $\varphi$ an endomorphism of $S$, with components $\varphi_1$, $\varphi_2$, $\varphi_3$.
--
--   - `Twist.shortExactKernelConeMap_naturality`: the morphism `shortExactKernelConeMap S`, from the shift by $1$ of $S_1$ to the mapping cone of the second morphism $g$ of $S$, satisfies: `shortExactKernelConeMap S` followed by the map of cones induced by $(\varphi_2,\varphi_3)$ equals the shift of $\varphi_1$ followed by `shortExactKernelConeMap S`.
--
--   Second part. Let $C$ and $U$ be schemes, $j\colon U\to C$ an open immersion, $a$, $b$ automorphisms of $U$ and $C$ with $b\circ j=j\circ a$, and $\partial$ the closed subscheme of $C$ defined by `mixedBoundaryIdeal j`, with inclusion $i$. For an abelian group $A$, let $S$ be the excision complex of $\underline A_C$ along $i$, with first term $S_1$ (the extension by zero of the restriction of $\underline A_C$ to the complement of $\partial$) and first morphism $f\colon S_1\to\underline A_C$.
--
--   - `Twist.returnSupportCoefficient`: the morphism $b^*S_1\to S_1$ obtained from the kernel property of $f$ applied to $b^*f$ followed by the canonical isomorphism $b^*\underline A_C\cong\underline A_C$; `Twist.returnSupportCoefficient_fac` states that followed by $f$ it is that composite.
--
--   Let $n$ be a natural number, $M$ a $\mathbb Z/n$-module, and `returnExcisionSequence j n M` the short complex of Godement complexes of $\mathbb Z/n$-modules of the excision complex of $\underline M_C$.
--
--   - `Twist.returnSupportGroupAction`, `Twist.returnExcisionSupportAction`: the endomorphism of the Godement group complex of $S_1$ given by `Godement.groupPullbackCoefficient` for $b$ and `returnSupportCoefficient`, and its restriction of scalars, an endomorphism of the first term of `returnExcisionSequence` (abbreviations).
--   - `Twist.returnExcisionGroup_f_eq`: the first morphism of `Godement.excisionGroupShortComplex` is `Normalized.groupCoefficientMap` of $f$.
--   - `Twist.returnExcision_group_f_square`, `Twist.returnExcision_group_f_square'`: the morphism induced by $f$ on Godement group complexes commutes with `returnSupportGroupAction` on the source and `groupPullbackCoefficient` for $b$ and $b^*\underline M_C\cong\underline M_C$ on the target, on underlying complexes of abelian groups and as morphisms of complexes of modules.
--   - `Twist.returnExcision_support_middle_square`: `returnExcisionSupportAction` followed by the first morphism of `returnExcisionSequence` equals that morphism followed by `returnExcisionMiddleAction j b n M`.
--   - `Twist.returnExcisionSequenceAction`: the endomorphism of the short complex `returnExcisionSequence j n M` with components `returnExcisionSupportAction`, `returnExcisionMiddleAction` and `returnExcisionBoundaryAction`.
--   - `Twist.scalarForgetQIso`, `Twist.scalarForgetQIso_square`: for a complex $P$ of modules over the group algebra of the trivial group over $\mathbb Z/n$, the isomorphism (the identity) between the classes, in the derived category of abelian groups, of the complex underlying $P$ and of the complex underlying its restriction of scalars to $\mathbb Z/n$; it is natural in endomorphisms of $P$.
--   - `Twist.supportGodementIso`: the isomorphism, in the derived category of abelian groups, between the derived global sections of $S_1$ (`derivedObject i` of $\underline M_C$) and the class of the complex underlying the first term of `returnExcisionSequence`.
--   - `Twist.supportGodementIso_square`: the morphism `Godement.pullbackCoefficientOnDerived` for $b$ and `returnSupportCoefficient` followed by `supportGodementIso` equals `supportGodementIso` followed by the class of the morphism underlying `returnExcisionSupportAction`.
--   - `Twist.constantOpenGodementIso_hom_eq`: the direct maps of `constantOpenGodementIso i n M` and of `supportGodementIso j n M` are equal.
--   - `Twist.returnSupport_native_square`: the same square as `supportGodementIso_square`, with `constantOpenGodementIso`.
--
--   Third part. Suppose moreover that $K$ is an algebraically closed field, $C$ is integral, $d\colon C\to\operatorname{Spec}K$ is proper and smooth of relative dimension $1$, $U$ is nonempty, $n\ne0$ is nonzero in $K$, and $M$ is finite and projective over $\mathbb Z/n$.
--
--   - `Twist.boundaryConeEquiv_Q_inv`: in the derived category of abelian groups, the class of the direct map of `constantCurveBoundaryConeEquiv` followed by the class of its inverse map is the identity.
--   - `Twist.returnOpenCocone_shifted_native_square`: the shift by $1$ of `pullbackCoefficientOnDerived` for $b$ and `returnSupportCoefficient`, followed by `constantOpenShiftedConeIso`, equals `constantOpenShiftedConeIso` followed by the class of the conjugate of `returnExcisionConeAction` by `constantCurveBoundaryConeEquiv`.
--   - `Twist.returnOpenCocone_native_square`: `pullbackCoefficientOnDerived` for $b$ and `returnSupportCoefficient`, followed by `constantOpenCoconeNativeIso`, equals `constantOpenCoconeNativeIso` followed by the class of the morphism underlying `returnOpenCoconeAction d j a b h n hn M`.
--   - `Twist.returnNativeIso`, `Twist.returnNativeBoundaryFinite`: two local instances, the morphism of $b$ is an isomorphism, and $d\circ i$ is finite.
--
--   **Formalization Note.** Schemes are in universe $0$, $K$ in `Type`, $A$ and $M$ in universe $1$; the trivial group is `PUnit`. The three theorems `supportGodementIso_square`, `constantOpenGodementIso_hom_eq` and `returnSupport_native_square` omit explicitly the hypotheses of the third part that they do not use. `scalarForgetQIso` takes a derived-category instance for abelian groups as an argument. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Abelian A]` is not a hypothesis of `returnSupportCoefficient`, `returnSupportCoefficient_fac`; `(h : j ≫ b.hom = a.hom ≫ j)` is not a hypothesis of `returnExcisionGroup_f_eq`, `supportGodementIso`, `constantOpenGodementIso_hom_eq`, `boundaryConeEquiv_Q_inv`; `[IsIntegral C]` is not a hypothesis of `supportGodementIso`, `supportGodementIso_square`, `constantOpenGodementIso_hom_eq`, `returnSupport_native_square`; `[Nonempty U]` is not a hypothesis of `supportGodementIso`, `supportGodementIso_square`, `constantOpenGodementIso_hom_eq`, `returnSupport_native_square`; `[NeZero n]` is not a hypothesis of `supportGodementIso`, `supportGodementIso_square`, `constantOpenGodementIso_hom_eq`, `returnSupport_native_square`; `[Module.Finite (ZMod n) M]` is not a hypothesis of `supportGodementIso`, `supportGodementIso_square`, `constantOpenGodementIso_hom_eq`, `returnSupport_native_square`; `[Module.Projective (ZMod n) M]` is not a hypothesis of `supportGodementIso`, `supportGodementIso_square`, `constantOpenGodementIso_hom_eq`, `returnSupport_native_square`; `(hn : (n : K) ≠ 0)` is not a hypothesis of `supportGodementIso`, `supportGodementIso_square`, `constantOpenGodementIso_hom_eq`, `returnSupport_native_square`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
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
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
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
import Mathlib.Tactic.NoncommRing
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
import Definitions.hex_a9.hex_fa.Def_WeilConjectures_CurveTrace_PerfectConstantCurveConeHomotopy
import Definitions.hex_14.hex_07.Def_WeilConjectures_CurveTrace_PerfectConstantCurveExcisionCone
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_21.hex_71.Def_WeilConjectures_CurveTrace_PerfectConstantOpenConeNative
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_57.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGodementGroupCoefficientSquare
import Definitions.hex_0b.hex_ed.Def_WeilConjectures_CurveTrace_PerfectGodementNativeGroupSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_da.hex_10.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientForget
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_2c.hex_f5.Def_WeilConjectures_CurveTrace_PerfectShortExactKernelCone
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_96.hex_e9.Def_WeilConjectures_CurveTrace_TraceCurveFinalBoundaryActionQuotient
import Definitions.hex_49.hex_a1.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionActions
import Definitions.hex_e0.hex_85.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionCone
import Definitions.hex_2e.hex_18.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionLinear
import Definitions.hex_88.hex_41.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryExcisionActionData
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_a3.hex_91.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_naturality
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedConeFiniteBoundary
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedExcisionActionIso

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

open WeilConjectures.CurveTrace.Trace.FinalMixedTrace

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

section KernelCone

open CochainComplex

variable {A : Type*} [Category A] [Abelian A] (S : ShortComplex (CochainComplex A ℤ))
  (φ : S ⟶ S)


theorem _root_.WeilConjectures.CurveTrace.Twist.shortExactKernelConeMap_naturality :
    WeilConjectures.CurveTrace.shortExactKernelConeMap S ≫ mappingCone.map S.g S.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm =
      φ.τ₁⟦(1 : ℤ)⟧' ≫ WeilConjectures.CurveTrace.shortExactKernelConeMap S := by
  have hd : mappingCone.descShortComplex S ≫ φ.τ₃ =
      mappingCone.map S.f S.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫ mappingCone.descShortComplex S := by
    ext n
    simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.descShortComplex, mappingCone.map]
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, φ.comm₂₃]
  have hr : φ.τ₁⟦(1 : ℤ)⟧' ≫ (mappingCone.rotateHomotopyEquiv S.f).hom =
      (mappingCone.rotateHomotopyEquiv S.f).hom ≫
        mappingCone.map (mappingCone.inr S.f) (mappingCone.inr S.f) φ.τ₂
          (mappingCone.map S.f S.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm) (by simp [mappingCone.map]) := by
    ext n
    simp [mappingCone.ext_to_iff _ n (n + 1) rfl, mappingCone.rotateHomotopyEquiv, mappingCone.map,
      mappingCone.lift_desc_f _ _ _ _ _ _ _ _ _ rfl,
      (mappingCone.inl S.f).leftShift_v 1 0 (neg_add_cancel 1) n n (add_zero n) (n + 1) (by lia),
      (HomComplex.Cochain.ofHom S.f).leftShift_v 1 1 (zero_add 1) n (n + 1) rfl (n + 1) (by lia)]
    erw [Category.id_comp]
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, φ.comm₁₂]
  have hmap : ∀ (a a' : S.X₂ ⟶ S.X₂) (b b' : mappingCone S.f ⟶ S.X₃) (h₁ h₂) (_ : a = a') (_ : b = b'),
      mappingCone.map (mappingCone.inr S.f) S.g a b h₁ = mappingCone.map (mappingCone.inr S.f) S.g a' b' h₂ := by
    rintro a a' b b' h₁ h₂ rfl rfl
    rfl
  unfold WeilConjectures.CurveTrace.shortExactKernelConeMap WeilConjectures.CurveTrace.shortExactQuotientConeMap
  rw [Category.assoc, ← mappingCone.map_comp, reassoc_of% hr, ← mappingCone.map_comp]
  exact congrArg ((mappingCone.rotateHomotopyEquiv S.f).hom ≫ ·)
    (hmap _ _ _ _ _ _ (by rw [Category.id_comp, Category.comp_id]) hd)

end KernelCone

variable {U C : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j]
  (a : Aut U) (b : Aut C) (h : j ≫ b.hom = a.hom ≫ j) (A : Ab.{1})

local instance _root_.WeilConjectures.CurveTrace.Twist.returnNativeIso : IsIso b.hom := b.isIso_hom


def _root_.WeilConjectures.CurveTrace.Twist.returnSupportCoefficient :
    (FiniteFields.Etale.smallEtalePullback b.hom).obj (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).X₁ ⟶
      (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).X₁ :=
  (WeilConjectures.Etale.excision_shortExact (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).fIsKernel.lift
    (KernelFork.ofι ((FiniteFields.Etale.smallEtalePullback b.hom).map
        (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).f ≫ (WeilConjectures.Etale.constIso b.hom A).hom) (by
      rw [Category.assoc, ← WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction_quotient j a b h A,
        ← CategoryTheory.Functor.map_comp_assoc,
        (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).zero,
        CategoryTheory.Functor.map_zero, zero_comp]))


theorem _root_.WeilConjectures.CurveTrace.Twist.returnSupportCoefficient_fac :
    WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h A ≫ (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).f =
      (FiniteFields.Etale.smallEtalePullback b.hom).map (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).f ≫
        (WeilConjectures.Etale.constIso b.hom A).hom :=
  (WeilConjectures.Etale.excision_shortExact (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C A)).fIsKernel.fac _
    WalkingParallelPair.zero

section FirstSquare

variable (n : ℕ) (M : ModuleCat.{1} (ZMod n))


abbrev _root_.WeilConjectures.CurveTrace.Twist.returnSupportGroupAction :=
  WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient b.hom
    (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₁ n
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))
    (fun _ => by
      change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])


abbrev _root_.WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction : End (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M).X₁ :=
  ((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (WeilConjectures.CurveTrace.Twist.returnSupportGroupAction j a b h n M)

theorem _root_.WeilConjectures.CurveTrace.Twist.returnExcision_group_f_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap (X := C)
        (F := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₁) n
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (1 : PUnit →* End _) (1 : PUnit →* End _)
        (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).f
        (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp])) ≫
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (WeilConjectures.CurveTrace.constantModuleKilled n M C) (1 : PUnit →* End _) (1 : PUnit →* End _)
        (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom (fun _ => by simp)) =
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Twist.returnSupportGroupAction j a b h n M) ≫
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap (X := C)
        (F := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₁) n
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (1 : PUnit →* End _) (1 : PUnit →* End _)
        (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).f
        (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp])) := by
  have hu := WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap_forget_square (X := C)
    (F := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₁) n
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
    (1 : PUnit →* End _) (1 : PUnit →* End _)
    (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).f
    (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp])
  have hw := WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient_forget_square b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n
    (WeilConjectures.CurveTrace.constantModuleKilled n M C) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
    (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom
    (fun _ => by simp)
  have hv := WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient_forget_square b.hom
    (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₁ n
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))
    (fun _ => by
      change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  have hs := congrArg (fun z => z.hom) (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_naturality b.hom
    (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).f
    (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).f
    (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M)) (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom
    (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient_fac j a b h (AddCommGrpCat.of M)).symm)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hs
  apply (cancel_mono (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso C (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n
    (WeilConjectures.CurveTrace.constantModuleKilled n M C) (1 : PUnit →* End _)).hom).1
  exact (Category.assoc _ _ _).trans <| (_ ≫= hw).trans <| ((reassoc_of% hu) _).trans <|
    (_ ≫= hs).trans <| ((reassoc_of% hv) _).symm.trans <| (_ ≫= hu.symm).trans
      (Category.assoc _ _ _).symm

theorem _root_.WeilConjectures.CurveTrace.Twist.returnExcisionGroup_f_eq :
    (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)).f =
    WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap (X := C)
        (F := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₁) n
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (1 : PUnit →* End _) (1 : PUnit →* End _)
        (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).f
        (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp]) := rfl

theorem _root_.WeilConjectures.CurveTrace.Twist.returnExcision_group_f_square' :
    (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)).f ≫
      WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (WeilConjectures.CurveTrace.constantModuleKilled n M C) (1 : PUnit →* End _) (1 : PUnit →* End _)
        (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom (fun _ => by simp) =
    WeilConjectures.CurveTrace.Twist.returnSupportGroupAction j a b h n M ≫
      (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
        (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)).f := by
  rw [WeilConjectures.CurveTrace.Twist.returnExcisionGroup_f_eq]
  apply ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact WeilConjectures.CurveTrace.Twist.returnExcision_group_f_square j a b h n M


theorem _root_.WeilConjectures.CurveTrace.Twist.returnExcision_support_middle_square :
    WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction j a b h n M ≫ (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M).f =
      (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M).f ≫ WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionMiddleAction j b n M := by
  simp only [WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence, WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex, ShortComplex.map_f,
    WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionMiddleAction, WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact (WeilConjectures.CurveTrace.Twist.returnExcision_group_f_square' j a b h n M).symm


def _root_.WeilConjectures.CurveTrace.Twist.returnExcisionSequenceAction : WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M ⟶ WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M where
  τ₁ := WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction j a b h n M
  τ₂ := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionMiddleAction j b n M
  τ₃ := WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionBoundaryAction j a b h n M
  comm₁₂ := WeilConjectures.CurveTrace.Twist.returnExcision_support_middle_square j a b h n M
  comm₂₃ := (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_middle_boundary_square j a b h n M).symm

end FirstSquare

section ScalarForget

variable (n : ℕ) [HasDerivedCategory Ab.{1}]


def _root_.WeilConjectures.CurveTrace.Twist.scalarForgetQIso (P : CochainComplex (ModuleCat.{1} (WeilConjectures.CurveTrace.TrivialGroupScalars.A.{0} n)) ℤ) :
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := Iso.refl _

theorem _root_.WeilConjectures.CurveTrace.Twist.scalarForgetQIso_square {P : CochainComplex (ModuleCat.{1} (WeilConjectures.CurveTrace.TrivialGroupScalars.A.{0} n)) ℤ}
    (x : P ⟶ P) :
    DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map x) ≫ (WeilConjectures.CurveTrace.Twist.scalarForgetQIso n P).hom =
    (WeilConjectures.CurveTrace.Twist.scalarForgetQIso n P).hom ≫ DerivedCategory.Q.map
      (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomologicalComplex (ComplexShape.up ℤ)).map x)) := by
  rw [WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnForget_scalar_map]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end ScalarForget

variable {K : Type} [Field K] [IsAlgClosed K] [IsIntegral C]
  (d : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d] [IsProper d] [Nonempty U]
  (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0)
  (M : ModuleCat.{1} (ZMod n)) [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

local instance _root_.WeilConjectures.CurveTrace.Twist.returnNativeBoundaryFinite : IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb


def _root_.WeilConjectures.CurveTrace.Twist.supportGodementIso :
    DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedObject (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M).X₁) :=
  WeilConjectures.CurveTrace.Godement.Normalized.groupDerivedIso C (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
    (WeilConjectures.Etale.const C (AddCommGrpCat.of M))) n
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (1 : PUnit →* End _) ≪≫
  WeilConjectures.CurveTrace.Twist.scalarForgetQIso n _

omit [IsIntegral C] [Nonempty U] [NeZero n] [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M] in
theorem _root_.WeilConjectures.CurveTrace.Twist.supportGodementIso_square :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))) ≫
      (WeilConjectures.CurveTrace.Twist.supportGodementIso j n M).hom =
    (WeilConjectures.CurveTrace.Twist.supportGodementIso j n M).hom ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction j a b h n M)) := by
  have H := WeilConjectures.CurveTrace.Godement.pullbackCoefficient_group_derived_square b.hom
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
    (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M)) n
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf_nsmul _ (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (1 : PUnit →* End _) (1 : PUnit →* End _) (fun _ => by
      change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  have S := WeilConjectures.CurveTrace.Twist.scalarForgetQIso_square n (WeilConjectures.CurveTrace.Twist.returnSupportGroupAction j a b h n M)
  simp only [WeilConjectures.CurveTrace.Twist.supportGodementIso, Iso.trans_hom]
  rw [Category.assoc]
  exact ((reassoc_of% H) _).trans (congrArg (_ ≫ ·) S)

omit [IsIntegral C] [Nonempty U] [NeZero n] [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M] in

theorem _root_.WeilConjectures.CurveTrace.Twist.constantOpenGodementIso_hom_eq :
    (WeilConjectures.CurveTrace.constantOpenGodementIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι n M).hom = (WeilConjectures.CurveTrace.Twist.supportGodementIso j n M).hom := by
  delta WeilConjectures.CurveTrace.constantOpenGodementIso WeilConjectures.CurveTrace.Twist.supportGodementIso WeilConjectures.CurveTrace.Twist.scalarForgetQIso
  exact (Category.comp_id _).symm

omit [IsIntegral C] [Nonempty U] [NeZero n] [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M] in

theorem _root_.WeilConjectures.CurveTrace.Twist.returnSupport_native_square :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))) ≫
      (WeilConjectures.CurveTrace.constantOpenGodementIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι n M).hom =
    (WeilConjectures.CurveTrace.constantOpenGodementIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι n M).hom ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction j a b h n M)) := by
  rw [WeilConjectures.CurveTrace.Twist.constantOpenGodementIso_hom_eq]
  exact WeilConjectures.CurveTrace.Twist.supportGodementIso_square j a b h n M


theorem _root_.WeilConjectures.CurveTrace.Twist.boundaryConeEquiv_Q_inv :
    DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).hom) ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).inv) =
      𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  rw [DerivedCategory.Q_map_eq_of_homotopy (C := Ab.{1}) ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomotopy
    (WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).homotopyHomInvId)]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]


theorem _root_.WeilConjectures.CurveTrace.Twist.returnOpenCocone_shifted_native_square :
    (DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))))⟦(1 : ℤ)⟧' ≫
      (WeilConjectures.CurveTrace.constantOpenShiftedConeIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι n M d hn).hom =
    (WeilConjectures.CurveTrace.constantOpenShiftedConeIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι n M d hn).hom ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          ((WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).hom ≫
            WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionConeAction j a b h n M ≫
            (WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).inv)) := by
  have hA := WeilConjectures.CurveTrace.Twist.returnSupport_native_square j a b h n M
  have hB := congrArg (fun z => DerivedCategory.Q.map
      (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map z))
    (WeilConjectures.CurveTrace.Twist.shortExactKernelConeMap_naturality (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M)
      (WeilConjectures.CurveTrace.Twist.returnExcisionSequenceAction j a b h n M))
  simp only [Functor.map_comp] at hB
  have hE := WeilConjectures.CurveTrace.Twist.boundaryConeEquiv_Q_inv j d n hn M
  rw [WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv_hom] at hE ⊢
  have hV := ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)).commShiftIso_inv_naturality (WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction j a b h n M) (1 : ℤ)
  have : QuasiIso (WeilConjectures.CurveTrace.constantCurveBoundaryConeComparison (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M) :=
    WeilConjectures.CurveTrace.constantCurveBoundaryConeComparison_quasiIso _ d n hn M
  have hEinv : DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).inv) =
      inv (DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.constantCurveBoundaryConeComparison (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M))) :=
    (IsIso.eq_inv_of_hom_inv_id hE)
  simp only [WeilConjectures.CurveTrace.constantOpenShiftedConeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
    asIso_inv, Category.assoc, Functor.map_comp, Iso.app_inv]
  rw [← Functor.map_comp_assoc (CategoryTheory.shiftFunctor (DerivedCategory Ab.{1}) (1 : ℤ)), hA,
    Functor.map_comp, Category.assoc, Functor.commShiftIso_inv_naturality_assoc,
    ← Functor.map_comp_assoc DerivedCategory.Q, hV, Functor.map_comp, Category.assoc]
  have hB' : DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ((CategoryTheory.shiftFunctor
          (HomologicalComplex (ModuleCat.{1} (ZMod n)) (ComplexShape.up ℤ)) (1 : ℤ)).map
            (WeilConjectures.CurveTrace.Twist.returnExcisionSupportAction j a b h n M))) ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.shortExactKernelConeMap (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex
          (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)))) =
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.shortExactKernelConeMap (WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex
          (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)))) ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionConeAction j a b h n M)) := hB.symm
  rw [reassoc_of% hB', IsIso.inv_hom_id_assoc, hEinv]


theorem _root_.WeilConjectures.CurveTrace.Twist.returnOpenCocone_native_square :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))) ≫
      (WeilConjectures.CurveTrace.constantOpenCoconeNativeIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).hom =
    (WeilConjectures.CurveTrace.constantOpenCoconeNativeIso (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).hom ≫
      DerivedCategory.Q.map (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction d j a b h n hn M)) := by
  have hA := WeilConjectures.CurveTrace.Twist.returnOpenCocone_shifted_native_square j a b h d n hn M
  have hu : DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))) ≫
      (shiftEquiv (DerivedCategory Ab.{1}) (1 : ℤ)).unitIso.hom.app (DerivedCategory.Plus.ι.obj
        (WeilConjectures.CurveTrace.CompactSupportModel.derivedObject (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))) =
      (shiftEquiv (DerivedCategory Ab.{1}) (1 : ℤ)).unitIso.hom.app (DerivedCategory.Plus.ι.obj
        (WeilConjectures.CurveTrace.CompactSupportModel.derivedObject (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))) ≫
      ((DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived b.hom
        (WeilConjectures.CurveTrace.CompactSupportModel.supportSheaf (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)))
        (WeilConjectures.CurveTrace.Twist.returnSupportCoefficient j a b h (AddCommGrpCat.of M))))⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' :=
    (shiftEquiv (DerivedCategory Ab.{1}) (1 : ℤ)).unitIso.hom.naturality _
  have hV := ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
    (ComplexShape.up ℤ)).commShiftIso_inv_naturality
      ((WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).hom ≫
        WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionConeAction j a b h n M ≫
        (WeilConjectures.CurveTrace.constantCurveBoundaryConeEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n hn M).inv) (-1 : ℤ)
  simp only [WeilConjectures.CurveTrace.constantOpenCoconeNativeIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc, WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnOpenCoconeAction]
  rw [reassoc_of% hu, ← Functor.map_comp_assoc (CategoryTheory.shiftFunctor (DerivedCategory Ab.{1}) (-1 : ℤ)),
    hA, Functor.map_comp, Category.assoc, Functor.commShiftIso_inv_naturality_assoc,
    ← Functor.map_comp DerivedCategory.Q, hV, Functor.map_comp]

end WeilConjectures.CurveTrace.Twist

end


