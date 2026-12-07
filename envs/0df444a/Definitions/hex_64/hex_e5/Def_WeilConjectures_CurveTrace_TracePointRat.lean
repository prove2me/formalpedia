-- Prove2me | Definitions.hex_64.hex_e5.Def_WeilConjectures_CurveTrace_TracePointRat
-- name    : WeilConjectures_CurveTrace_TracePointRat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:56.657928+00:00
-- url     : https://prove2.me/theorems/64e5219c-ab39-56af-a0c9-5dcd103019b0
-- title:
--   Rational points of an open of a finite scheme over a finite field give Frobenius-fixed geometric points; stalks of extended pulled-back sheaves
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$ with $p^e$ elements, $c\colon Z\to\operatorname{Spec}\kappa$ a finite morphism, $j\colon W\to Z$ an open immersion, $n\neq0$ and $r\neq0$ natural numbers. Sheaves are sheaves of $\mathbb Z/n$-modules; for a sheaf $F$ on $W$, `shriekPullTerm n c j F` is its pullback to $W_{\bar\kappa}$ extended by zero to $Z_{\bar\kappa}$. `RatPt p c j r` is the set of points of $W$ with values in the extension $\kappa_r$ of degree $r$, over $\kappa$.
--
--   - `isIso_shriekPullBeta_app`, `isIso_betaAb_shriekPullBeta`: the Frobenius map of `shriekPullTerm n c j F`, and its version on underlying abelian sheaves, are isomorphisms (instances); `shriekPullBetaIso` is the latter as an isomorphism.
--   - `frobPointPerm`: the Frobenius permutation of the $\bar\kappa$-points of $Z_{\bar\kappa}$ (an abbreviation).
--   - `OverOpen`: the property of such a point of lying in $W_{\bar\kappa}$.
--   - `ratPtGeomPoint`: the geometric point attached to a point of `RatPt` through a chosen embedding $\kappa_r\to\bar\kappa$; `ratPtGeomPoint_fst` gives its image in $Z$, `ratPtGeomPoint_fixed` says it is fixed by the $r$-th iterate of the Frobenius permutation, `ratPtGeomPoint_overOpen` that it lies in the open.
--   - `ratPtToFixed`: the resulting map from `RatPt` to the set of geometric points fixed by the $r$-th iterate and lying in the open.
--   - `pullbackStalkIso`: for a morphism $x\colon Y'\to Y$ and a geometric point $s$ of $Y'$, the isomorphism between the stalk of $x^*F$ at $s$ and the stalk of $F$ at $s\,;x$.
--   - `ptField`, `ptSpec`, `ptSheaf`, `ptGeomPoint`: the field $\kappa_r$, its spectrum, the pullback of $F$ to a rational point, and the chosen geometric point of $(\operatorname{Spec}\kappa_r)_{\bar\kappa_r}$ (abbreviations); `ptGeomPoint_fixed`: it is fixed by all iterates of Frobenius.
--   - `modelStalkIso`: the stalk of `shriekPullTerm n c j F` at a geometric point lying in the open is isomorphic to the stalk of $F$ at the image point of $W$.
--   - `shriekPullDescentIso`: the underlying abelian sheaf of `shriekPullTerm n c j F` is isomorphic to the pullback to $Z_{\bar\kappa}$ of $j_!$ of the underlying abelian sheaf of $F$. All declarations are in the namespace `Trace`.
--
--   **Formalization Note.** Schemes and fields are in universe $0$. Two local instances give finiteness and decidable equality of sets of points. The file does not state that `ratPtToFixed` is bijective. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[NeZero n]` is not a hypothesis of `isIso_shriekPullBeta_app`, `isIso_betaAb_shriekPullBeta`, `shriekPullBetaIso`, `pullbackStalkIso`, `ptSheaf`, `modelStalkIso`, `shriekPullDescentIso`; `(hnF : n • 𝟙 F = 0)` is not a hypothesis of `isIso_shriekPullBeta_app`, `isIso_betaAb_shriekPullBeta`, `shriekPullBetaIso`, `pullbackStalkIso`, `ptSheaf`, `modelStalkIso`, `shriekPullDescentIso`; `[Finite κ]` is not a hypothesis of `OverOpen`, `ptField`, `ptSpec`, `ptGeomPoint`, `modelStalkIso`, `shriekPullDescentIso`; `[CharP κ p]` is not a hypothesis of `OverOpen`, `modelStalkIso`, `shriekPullDescentIso`; `[IsFinite c]` is not a hypothesis of `isIso_shriekPullBeta_app`, `isIso_betaAb_shriekPullBeta`, `shriekPullBetaIso`, `frobPointPerm`, `OverOpen`, `ratPtGeomPoint`, `ptSheaf`, `modelStalkIso`, `shriekPullDescentIso`; `[IsOpenImmersion j]` is not a hypothesis of `OverOpen`, `ratPtGeomPoint`, `ptSheaf`; `[NeZero r]` is not a hypothesis of `ptField`, `ptSpec`, `ptGeomPoint`; `(he : Nat.card κ = p ^ e)` is not a hypothesis of `ratPtGeomPoint`, `ratPtGeomPoint_fst`, `ratPtGeomPoint_overOpen`, `ptField`, `ptSpec`, `ptSheaf`, `ptGeomPoint`, `ptGeomPoint_fixed`, `modelStalkIso`, `shriekPullDescentIso`. The file also declares the local instances `tpDecEq`, `tpFintype`, not named above.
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
import Definitions.hex_0a.hex_05.Def_WeilConjectures_CurveTrace_PerfectFinitePointDescendedFrobenius
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_06.hex_7c.Def_WeilConjectures_CurveTrace_TraceCoefficientDescent
import Definitions.hex_cb.hex_f2.Def_WeilConjectures_CurveTrace_TraceCoefficientPullback
import Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement
import Definitions.hex_f0.hex_7d.Def_WeilConjectures_CurveTrace_TraceGodementTotalBase
import Definitions.hex_55.hex_c2.Def_WeilConjectures_CurveTrace_TracePoint
import Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections
import Definitions.hex_9c.hex_5f.Def_WeilConjectures_CurveTrace_TraceShriekBaseChange
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
import Definitions.hex_4a.hex_c9.Def_WeilConjectures_TraceFormula_NoetherCountFrob
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent
import Definitions.hex_00.hex_e6.Def_WeilConjectures_TraceFormula_NoetherFixedFrob
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_55.hex_68.Thm_WeilConjectures_TraceFormula_Noether_bijective_pointsToFixed
import Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

local instance _root_.WeilConjectures.CurveTrace.Trace.tpDecEq {K : Type} [Field K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K)) :
    DecidableEq (WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) := Classical.decEq _

local instance _root_.WeilConjectures.CurveTrace.Trace.tpFintype {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
    (g : Z ⟶ Spec (.of K)) [IsFinite g] : Fintype (WeilConjectures.Etale.FibPt g (𝟙 (Spec (.of K)))) := by
  letI := WeilConjectures.Etale.fibPt_finite (f := g) (s := 𝟙 (Spec (.of K)))
  exact Fintype.ofFinite _

section Generic

variable {K : Type} [Field K] [IsAlgClosed K] {Z : Scheme.{0}}
  (g : Z ⟶ Spec (.of K)) [IsFinite g] (f : Aut Z)
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) (n : ℕ) [NeZero n] (hnF : n • 𝟙 F = 0)
  (a : (FiniteFields.Etale.smallEtalePullback f.hom).obj F ≅ F)
  (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)

end Generic

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

variable {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) [IsFinite c] (j : W ⟶ Z) [IsOpenImmersion j]

instance _root_.WeilConjectures.CurveTrace.Trace.isIso_shriekPullBeta_app (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) : IsIso ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app F) := by
  rw [WeilConjectures.CurveTrace.Trace.shriekPullBeta_app]
  infer_instance

instance _root_.WeilConjectures.CurveTrace.Trace.isIso_betaAb_shriekPullBeta (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) :
    IsIso (WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app F)) := by
  unfold WeilConjectures.CurveTrace.Trace.betaAb
  infer_instance


abbrev _root_.WeilConjectures.CurveTrace.Trace.shriekPullBetaIso (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) :
    (FiniteFields.Etale.smallEtalePullback (asIso (inv (WeilConjectures.Etale.tauSigma p c))).hom).obj
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) ≅
      (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F) :=
  asIso (WeilConjectures.CurveTrace.Trace.betaAb n (inv (WeilConjectures.Etale.tauSigma p c)) ((WeilConjectures.CurveTrace.Trace.shriekPullBeta n p c j).app F))


abbrev _root_.WeilConjectures.CurveTrace.Trace.frobPointPerm (e : ℕ) (he : Nat.card κ = p ^ e) :=
  WeilConjectures.CurveTrace.finitePointPermutation (WeilConjectures.Etale.geomToSpec c) (asIso (inv (WeilConjectures.Etale.tauSigma p c)))
    (WeilConjectures.CurveTrace.descendedPointFieldIso (k := κ) p e) (WeilConjectures.CurveTrace.descendedPointFrobenius_base p c e he)


def _root_.WeilConjectures.CurveTrace.Trace.OverOpen (t : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure κ))))) : Prop :=
  ∃ v, WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j v = t.val default

open WeilConjectures.TraceFormula.Noether (extEmb sigmaPow frobPerm_iterate_fst sigmaPow_extEmb extEmb_algebraMap spec_comp_injective pointsToFixed bijective_pointsToFixed fixedField natCard_extension_eq)

section Bijection

variable (r : ℕ) [NeZero r] (e : ℕ) (he : Nat.card κ = p ^ e)


def _root_.WeilConjectures.CurveTrace.Trace.ratPtGeomPoint (x : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) :
    WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure κ)))) :=
  ⟨pullback.lift (Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Noether.extEmb p r)) ≫ x.1 ≫ j) (𝟙 _) (by
      rw [Category.assoc, Category.assoc, x.2, Category.id_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext (WeilConjectures.TraceFormula.Noether.extEmb_algebraMap p r)),
    pullback.lift_snd _ _ _⟩

lemma _root_.WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_fst (x : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) :
    (WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x).1 ≫ pullback.fst c (WeilConjectures.Etale.toBase κ) =
      Spec.map (CommRingCat.ofHom (WeilConjectures.TraceFormula.Noether.extEmb p r)) ≫ x.1 ≫ j :=
  pullback.lift_fst _ _ _

lemma _root_.WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_fixed (x : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) :
    (WeilConjectures.CurveTrace.Trace.frobPointPerm p c e he : _ → _)^[r] (WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x) = WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x := by
  apply Subtype.ext
  apply pullback.hom_ext
  · rw [WeilConjectures.TraceFormula.Noether.frobPerm_iterate_fst p e he c r, WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_fst, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext (WeilConjectures.TraceFormula.Noether.sigmaPow_extEmb p e he r)
  · exact (((WeilConjectures.CurveTrace.Trace.frobPointPerm p c e he : _ → _)^[r] (WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x)).2).trans
      (WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x).2.symm

lemma _root_.WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_overOpen (x : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) :
    WeilConjectures.CurveTrace.Trace.OverOpen c j (WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x) := by
  have hmem : (WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x).1 default ∈
      Set.range (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) := by
    rw [IsOpenImmersion.range_pullbackSnd]
    change pullback.fst c (WeilConjectures.Etale.toBase κ) ((WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x).1 default) ∈ Set.range j
    rw [← Scheme.Hom.comp_apply, WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_fst]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans (by rw [Scheme.Hom.comp_apply]; rfl)⟩
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv⟩


def _root_.WeilConjectures.CurveTrace.Trace.ratPtToFixed (x : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) :
    {t // (WeilConjectures.CurveTrace.Trace.frobPointPerm p c e he : _ → _)^[r] t = t ∧ WeilConjectures.CurveTrace.Trace.OverOpen c j t} :=
  ⟨WeilConjectures.CurveTrace.Trace.ratPtGeomPoint p c j r x, WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_fixed p c j r e he x, WeilConjectures.CurveTrace.Trace.ratPtGeomPoint_overOpen p c j r x⟩

end Bijection

section PointModel

variable {Y Y' : Scheme.{0}}


def _root_.WeilConjectures.CurveTrace.Trace.pullbackStalkIso (x : Y' ⟶ Y) (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves Y n) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y') :
    (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y' n).obj ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n x).obj F)) ≅
      (WeilConjectures.Etale.sf (Scheme.pointSmallEtale (s ≫ x))).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor Y n).obj F) :=
  (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).mapIso ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n x).app F) ≪≫
    ((WeilConjectures.Etale.sheafFiberPullbackIso x s).app _).symm

end PointModel

section LocalTerm

variable (r : ℕ) [NeZero r]


abbrev _root_.WeilConjectures.CurveTrace.Trace.ptField : Type := FiniteField.Extension κ p r

abbrev _root_.WeilConjectures.CurveTrace.Trace.ptSpec : Scheme.{0} := Spec (.of (WeilConjectures.CurveTrace.Trace.ptField (κ := κ) p r))

abbrev _root_.WeilConjectures.CurveTrace.Trace.ptSheaf (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) (x : WeilConjectures.CurveTrace.Trace.RatPt (κ := κ) p c j r) : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves (WeilConjectures.CurveTrace.Trace.ptSpec (κ := κ) p r) n :=
  (WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullback n x.1).obj F


abbrev _root_.WeilConjectures.CurveTrace.Trace.ptGeomPoint : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec (𝟙 (WeilConjectures.CurveTrace.Trace.ptSpec (κ := κ) p r)))
    (𝟙 (Spec (.of (AlgebraicClosure (WeilConjectures.CurveTrace.Trace.ptField (κ := κ) p r))))) :=
  (WeilConjectures.CurveTrace.Trace.fibPt_point_nonempty (WeilConjectures.CurveTrace.Trace.ptField (κ := κ) p r)).some

theorem _root_.WeilConjectures.CurveTrace.Trace.ptGeomPoint_fixed (e' : ℕ) (he' : Nat.card (WeilConjectures.CurveTrace.Trace.ptField (κ := κ) p r) = p ^ e') (m : ℕ) :
    (WeilConjectures.CurveTrace.Trace.frobPointPerm p (𝟙 (WeilConjectures.CurveTrace.Trace.ptSpec (κ := κ) p r)) e' he' : _ → _)^[m] (WeilConjectures.CurveTrace.Trace.ptGeomPoint (κ := κ) p r) =
      WeilConjectures.CurveTrace.Trace.ptGeomPoint (κ := κ) p r := by
  haveI := WeilConjectures.CurveTrace.Trace.fibPt_point_subsingleton (WeilConjectures.CurveTrace.Trace.ptField (κ := κ) p r)
  exact Subsingleton.elim _ _

end LocalTerm

open EtalePointExtension

open WeilConjectures.TraceFormula.Noether (sigmaPow_apply)


def _root_.WeilConjectures.CurveTrace.Trace.modelStalkIso {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) (j : W ⟶ Z) [IsOpenImmersion j]
    (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) (t : WeilConjectures.Etale.FibPt (WeilConjectures.Etale.geomToSpec c) (𝟙 (Spec (.of (AlgebraicClosure κ)))))
    (u : Spec (.of (AlgebraicClosure κ)) ⟶ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricOpen c j)
    (hu : u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j = t.val) :
    (WeilConjectures.Etale.sf (Scheme.pointSmallEtale t.val)).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F)) ≅
      (WeilConjectures.Etale.sf (Scheme.pointSmallEtale (u ≫ WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j))).obj
        ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F) :=
  eqToIso (congrArg (fun s => (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj
      ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F))) hu.symm) ≪≫
    WeilConjectures.CurveTrace.Trace.shriekPullStalkIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) u F


def _root_.WeilConjectures.CurveTrace.Trace.shriekPullDescentIso {Z W : Scheme.{0}} (c : Z ⟶ Spec (.of κ)) (j : W ⟶ Z) [IsOpenImmersion j]
    (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves W n) :
    (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor (WeilConjectures.Etale.geom c) n).obj (WeilConjectures.CurveTrace.Trace.shriekPullTerm n c j F) ≅
      (FiniteFields.Etale.smallEtalePullback (pullback.fst c (WeilConjectures.Etale.toBase κ))).obj ((WeilConjectures.Etale.shriek j).obj ((WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.forgetFunctor W n).obj F)) :=
  (WeilConjectures.Etale.shriek (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)).mapIso
      ((WeilConjectures.CurveTrace.FrameClass.DerivedLocal.coefficientPullbackForgetIso n (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j)).app F) ≪≫
    ((WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCartesianIso j (pullback.fst c (WeilConjectures.Etale.toBase κ))
      (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricProjection c j) (WeilConjectures.CurveTrace.CompactFrobenius.compactGeometricInclusion c j)
      (IsPullback.of_hasPullback _ _)).app _).symm

end WeilConjectures.CurveTrace.Trace

end


