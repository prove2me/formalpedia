-- Prove2me | Definitions.hex_9f.hex_66.Def_WeilConjectures_CurveTrace_TwistRootCurveH1
-- name    : WeilConjectures_CurveTrace_TwistRootCurveH1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:55.163703+00:00
-- url     : https://prove2.me/theorems/9f66ce44-b8ae-515a-aad1-7b49e9f93456
-- title:
--   A smooth proper curve over $\bar{\mathbb F}_q$ with a Frobenius-semilinear automorphism: maps on $\operatorname{Pic}^0$, $H^1$ as torsion of $\operatorname{Pic}^0$, a matrix of Weil pairings
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $d\colon C\to\operatorname{Spec}\bar k$ proper and smooth of relative dimension $1$ with $C$ integral, $m$ a natural number and $b$ an automorphism of $C$ lying over the automorphism of $\operatorname{Spec}\bar k$ induced by the inverse of the $p^m$-power Frobenius. Write $\operatorname{Pic}^0$ for the degree-$0$ divisor class group of the function field $\bar k(C)$ over $\bar k$.
--
--   - `Twist.rootSemilin`: the semilinear automorphism of $\bar k(C)$ over $\bar k$ induced by $b$ (an abbreviation).
--   - `Twist.rootH1Pic`: the endomorphism of $\operatorname{Pic}^0$ equal to $p^m$ times the action of that semilinear automorphism; `Twist.rootInvPic`: the action of its inverse (abbreviations).
--   - `Twist.rootH1TorsEquiv`: for $n\neq0$ invertible in $\bar k$ and a primitive $n$-th root of unity $\zeta$, an additive isomorphism $H^1(C_{\mathrm{et}},\mathbb Z/n)\cong\operatorname{Pic}^0[n]$.
--
--   Let $\ell$ be a prime invertible in $\bar k$, $(\zeta_\nu)$ a compatible system of primitive $\ell^{\nu+1}$-th roots of unity, and assume $\#\operatorname{Pic}^0[\ell^{\nu+1}]=\ell^{a(\nu+1)}$ for all $\nu$.
--
--   - `Twist.rToT`, `Twist.rToT_bijective`: the identification of two descriptions of the $n$-torsion of $\operatorname{Pic}^0$. The bijectivity statement requires neither $k$ finite nor $d$ proper or smooth.
--   - `Twist.rfinite_torsion`: $\operatorname{Pic}^0[\ell^{\nu+1}]$ is finite. This statement requires neither $k$ finite of characteristic $p$ nor $d$ proper or smooth.
--   - `Twist.rexists_wp`, `Twist.rwp`: there exists a perfect divisorial Weil pairing datum on $\operatorname{Pic}^0[\ell^{\nu+1}]$, and a chosen one.
--   - `Twist.rwβ`, `Twist.rwβ_apply`: the biadditive pairing on $\operatorname{Pic}^0[\ell^{\nu+1}]$ with values in $\mathbb Z/\ell^{\nu+1}$ obtained from the chosen Weil pairing by the discrete logarithm in base $\zeta_\nu$.
--   - `Twist.rwβ_compat`: $\beta_\nu(\ell x,\ell y)=\beta_{\nu+1}(x,y)\bmod\ell^{\nu+1}$.
--   - `Twist.rweilMatrix`: assuming multiplication by $\ell$ surjective on $\operatorname{Pic}^0$, the $a\times a$ matrix over $\mathbb Z_\ell$ of these pairings in a compatible system of bases.
--
--   **Formalization Note.** Schemes and $k$ are in universe $0$. The Weil pairing data are chosen by `Exists.choose` for each $\nu$; the file proves the stated compatibility `rwβ_compat` for these choices. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `rootSemilin`, `rootH1Pic`, `rootInvPic`, `rootH1TorsEquiv`, `rToT`, `rToT_bijective`, `rfinite_torsion`; `[CharP k p]` is not a hypothesis of `rootH1TorsEquiv`, `rToT`, `rToT_bijective`, `rfinite_torsion`; `[IsProper d]` is not a hypothesis of `rootSemilin`, `rootH1Pic`, `rootInvPic`, `rToT`, `rToT_bijective`, `rfinite_torsion`; `[SmoothOfRelativeDimension 1 d]` is not a hypothesis of `rootSemilin`, `rootH1Pic`, `rootInvPic`, `rToT`, `rToT_bijective`, `rfinite_torsion`; `(hbase : b.hom ≫ d = d ≫ Spec.map (CommRingCat.ofHom ((iterateFrobeniusEquiv (AlgebraicClosure k) p m).symm.toRingHom)))` is not a hypothesis of `rootH1TorsEquiv`, `rToT`, `rToT_bijective`, `rfinite_torsion`, `rexists_wp`, `rwp`, `rwβ`, `rwβ_apply`, `rwβ_compat`, `rweilMatrix`; `(hℓ : (ℓ : AlgebraicClosure k) ≠ 0)` is not a hypothesis of `rToT`, `rToT_bijective`, `rfinite_torsion`; `(hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1)))` is not a hypothesis of `rfinite_torsion`, `rexists_wp`, `rwp`; `(hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)` is not a hypothesis of `rfinite_torsion`, `rexists_wp`, `rwp`, `rwβ`, `rwβ_apply`; `(hcard : letI := WeilConjectures.Etale.ffAlg d ∀ ν, Nat.card (WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) (ℓ ^ (ν + 1))) = ℓ ^ (a * (ν + 1)))` is not a hypothesis of `rToT`, `rToT_bijective`.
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
import Mathlib.FieldTheory.RatFunc.Basic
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
import Mathlib.NumberTheory.FunctionField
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
import Definitions.hex_3e.hex_56.Def_WeilConjectures_Curve_WeilPairingCurve
import Definitions.hex_88.hex_49.Def_WeilConjectures_Curve_WeilPairingFrob
import Definitions.hex_c9.hex_52.Def_WeilConjectures_Curve_WeilPairingLevels
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_51.hex_93.Def_WeilConjectures_Etale_CurveH1System
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Definitions.hex_15.hex_36.Def_WeilConjectures_Etale_GeomFrobPic
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_3c.hex_ca.Def_WeilConjectures_Etale_PairingMatrix
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d] (m : ℕ) (b : Aut C)
  (hbase : b.hom ≫ d = d ≫ Spec.map (CommRingCat.ofHom
    ((iterateFrobeniusEquiv (AlgebraicClosure k) p m).symm.toRingHom)))


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootSemilin :
    letI := WeilConjectures.Etale.ffAlg d
    SemilinearAut (AlgebraicClosure k) C.functionField :=
  letI := WeilConjectures.Etale.ffAlg d
  WeilConjectures.Curve.semilinAut (iterateFrobeniusEquiv (AlgebraicClosure k) p m).symm (WeilConjectures.Etale.psiFF b.hom)
    (WeilConjectures.Etale.psiFF_base b.hom d d _ hbase)


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootH1Pic :
    letI := WeilConjectures.Etale.ffAlg d
    Pic0 (AlgebraicClosure k) C.functionField →+ Pic0 (AlgebraicClosure k) C.functionField :=
  letI := WeilConjectures.Etale.ffAlg d
  (p ^ m) • DistribSMul.toAddMonoidHom (Pic0 (AlgebraicClosure k) C.functionField)
    (WeilConjectures.CurveTrace.Twist.rootSemilin p d m b hbase)


abbrev _root_.WeilConjectures.CurveTrace.Twist.rootInvPic :
    letI := WeilConjectures.Etale.ffAlg d
    Pic0 (AlgebraicClosure k) C.functionField →+ Pic0 (AlgebraicClosure k) C.functionField :=
  letI := WeilConjectures.Etale.ffAlg d
  DistribSMul.toAddMonoidHom (Pic0 (AlgebraicClosure k) C.functionField)
    (WeilConjectures.CurveTrace.Twist.rootSemilin p d m b hbase)⁻¹


def _root_.WeilConjectures.CurveTrace.Twist.rootH1TorsEquiv (n : ℕ) [NeZero n] (hn : (n : AlgebraicClosure k) ≠ 0)
    {ζ : AlgebraicClosure k} (hζ : IsPrimitiveRoot ζ n) :
    letI := WeilConjectures.Etale.ffAlg d
    (WeilConjectures.Etale.constZN C n).H 1 ≃+ WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) n :=
  letI := WeilConjectures.Etale.ffAlg d
  haveI := WeilConjectures.Etale.hasPrincipalDivisors_ff d
  (WeilConjectures.Etale.hIso (asIso (WeilConjectures.Etale.phi d n hζ)) 1).trans
    ((WeilConjectures.Etale.H1muEquivPic d n hn).trans (WeilConjectures.Curve.torsPicEquiv n (NeZero.ne n)).symm)

section Pairing

variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : AlgebraicClosure k) ≠ 0)
  {ζ : ℕ → AlgebraicClosure k} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1)))
  (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)
  {a : ℕ} (hcard : letI := WeilConjectures.Etale.ffAlg d
    ∀ ν, Nat.card (WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) (ℓ ^ (ν + 1))) = ℓ ^ (a * (ν + 1)))


def _root_.WeilConjectures.CurveTrace.Twist.rToT (n : ℕ) :
    letI := WeilConjectures.Etale.ffAlg d
    WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) n →+
      Pic0.torsion (AlgebraicClosure k) C.functionField n :=
  letI := WeilConjectures.Etale.ffAlg d
  { toFun := fun x => ⟨x.1, by rw [← WeilConjectures.Curve.tors_eq_torsion]; exact x.2⟩
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

omit [Finite k] [IsProper d] [SmoothOfRelativeDimension 1 d] in
lemma _root_.WeilConjectures.CurveTrace.Twist.rToT_bijective (n : ℕ) : Function.Bijective (WeilConjectures.CurveTrace.Twist.rToT d n) := by
  letI := WeilConjectures.Etale.ffAlg d
  exact ⟨fun x y h ↦ Subtype.ext (congrArg Subtype.val h),
    fun y ↦ ⟨⟨y.1, by rw [WeilConjectures.Curve.tors_eq_torsion]; exact y.2⟩, rfl⟩⟩

include hcard in
omit [Finite k] [CharP k p] [IsProper d] [SmoothOfRelativeDimension 1 d] in
lemma _root_.WeilConjectures.CurveTrace.Twist.rfinite_torsion (ν : ℕ) :
    letI := WeilConjectures.Etale.ffAlg d
    Finite (Pic0.torsion (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1))) := by
  letI := WeilConjectures.Etale.ffAlg d
  have : Finite (WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) (ℓ ^ (ν + 1))) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  exact Finite.of_surjective _ (WeilConjectures.CurveTrace.Twist.rToT_bijective d _).2

include p hℓ hcard in
lemma _root_.WeilConjectures.CurveTrace.Twist.rexists_wp (ν : ℕ) :
    letI := WeilConjectures.Etale.ffAlg d
    haveI := WeilConjectures.isCurveOver_functionField d
    ∃ w : DivisorialWeilPairingData (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)),
      w.Perfect := by
  letI := WeilConjectures.Etale.ffAlg d
  have := WeilConjectures.isCurveOver_functionField d
  have := WeilConjectures.CurveTrace.Twist.rfinite_torsion d ℓ hcard ν
  exact WeilConjectures.Curve.exists_perfect_weilPairing_of_hfg p _
    (WeilConjectures.Etale.exists_transcendental_finiteDimensional d) _ (WeilConjectures.Etale.natCast_pow_ne_zero ℓ hℓ _)


def _root_.WeilConjectures.CurveTrace.Twist.rwp (ν : ℕ) :
    letI := WeilConjectures.Etale.ffAlg d
    haveI := WeilConjectures.isCurveOver_functionField d
    DivisorialWeilPairingData (AlgebraicClosure k) C.functionField (ℓ ^ (ν + 1)) :=
  (WeilConjectures.CurveTrace.Twist.rexists_wp p d ℓ hℓ hcard ν).choose


def _root_.WeilConjectures.CurveTrace.Twist.rwβ (ν : ℕ) :
    letI := WeilConjectures.Etale.ffAlg d
    WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) (ℓ ^ (ν + 1)) →+
      WeilConjectures.Etale.tors (Pic0 (AlgebraicClosure k) C.functionField) (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)) :=
  letI := WeilConjectures.Etale.ffAlg d
  haveI := WeilConjectures.isCurveOver_functionField d
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk'
      (fun y ↦ WeilConjectures.Curve.zlog (hζ ν) ((WeilConjectures.CurveTrace.Twist.rwp p d ℓ hℓ hcard ν).pair (WeilConjectures.CurveTrace.Twist.rToT d _ x) (WeilConjectures.CurveTrace.Twist.rToT d _ y)))
      fun y y' ↦ by
        rw [map_add, DivisorialWeilPairingData.pair_add_right, WeilConjectures.Curve.zlog_mul _
          (WeilConjectures.Curve.pair_pow_eq_one' _ _ _) (WeilConjectures.Curve.pair_pow_eq_one' _ _ _)])
    fun x x' ↦ by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [map_add, DivisorialWeilPairingData.pair_add_left, WeilConjectures.Curve.zlog_mul _
        (WeilConjectures.Curve.pair_pow_eq_one' _ _ _) (WeilConjectures.Curve.pair_pow_eq_one' _ _ _)]

lemma _root_.WeilConjectures.CurveTrace.Twist.rwβ_apply (ν : ℕ) (x y) :
    letI := WeilConjectures.Etale.ffAlg d
    haveI := WeilConjectures.isCurveOver_functionField d
    WeilConjectures.CurveTrace.Twist.rwβ p d ℓ hℓ hζ hcard ν x y =
      WeilConjectures.Curve.zlog (hζ ν) ((WeilConjectures.CurveTrace.Twist.rwp p d ℓ hℓ hcard ν).pair (WeilConjectures.CurveTrace.Twist.rToT d _ x) (WeilConjectures.CurveTrace.Twist.rToT d _ y)) := rfl

include hζℓ in
lemma _root_.WeilConjectures.CurveTrace.Twist.rwβ_compat (ν : ℕ) (x y) :
    WeilConjectures.CurveTrace.Twist.rwβ p d ℓ hℓ hζ hcard ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) =
      WeilConjectures.Etale.redZ ν (WeilConjectures.CurveTrace.Twist.rwβ p d ℓ hℓ hζ hcard (ν + 1) x y) := by
  letI := WeilConjectures.Etale.ffAlg d
  have := WeilConjectures.isCurveOver_functionField d
  have hne : NeZero (ℓ ^ (ν + 1) * ℓ) :=
    ⟨mul_ne_zero (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero) (Fact.out : ℓ.Prime).ne_zero⟩
  have hred := WeilConjectures.Curve.pair_reduce (n := ℓ ^ (ν + 1)) (c := ℓ) (Fact.out : ℓ.Prime).ne_zero
    (WeilConjectures.CurveTrace.Twist.rwp p d ℓ hℓ hcard ν) (WeilConjectures.CurveTrace.Twist.rwp p d ℓ hℓ hcard (ν + 1)) (WeilConjectures.CurveTrace.Twist.rToT d _ x) (WeilConjectures.CurveTrace.Twist.rToT d _ y)
  rw [WeilConjectures.CurveTrace.Twist.rwβ_apply, WeilConjectures.CurveTrace.Twist.rwβ_apply]
  have h1 : WeilConjectures.CurveTrace.Twist.rToT d _ (WeilConjectures.Etale.mulL ℓ ν x) = ⟨ℓ • ((WeilConjectures.CurveTrace.Twist.rToT d _ x : Pic0.torsion _ _ (ℓ ^ (ν + 1) * ℓ)) :
      Pic0 (AlgebraicClosure k) C.functionField), WeilConjectures.Curve.nsmul_mem_torsion (WeilConjectures.CurveTrace.Twist.rToT d _ x).2⟩ :=
    rfl
  have h2 : WeilConjectures.CurveTrace.Twist.rToT d _ (WeilConjectures.Etale.mulL ℓ ν y) = ⟨ℓ • ((WeilConjectures.CurveTrace.Twist.rToT d _ y : Pic0.torsion _ _ (ℓ ^ (ν + 1) * ℓ)) :
      Pic0 (AlgebraicClosure k) C.functionField), WeilConjectures.Curve.nsmul_mem_torsion (WeilConjectures.CurveTrace.Twist.rToT d _ y).2⟩ :=
    rfl
  rw [h1, h2, hred]
  exact WeilConjectures.Curve.zlog_pow_of (hζ ν) (hζ (ν + 1)) (hζℓ ν) (WeilConjectures.Curve.pair_pow_eq_one' _ _ _)

variable (hdiv : letI := WeilConjectures.Etale.ffAlg d
  ∀ y : Pic0 (AlgebraicClosure k) C.functionField, ∃ x, ℓ • x = y)


def _root_.WeilConjectures.CurveTrace.Twist.rweilMatrix : Matrix (Fin a) (Fin a) ℤ_[ℓ] :=
  letI := WeilConjectures.Etale.ffAlg d
  WeilConjectures.Etale.pairMatrix hdiv hcard (WeilConjectures.CurveTrace.Twist.rwβ p d ℓ hℓ hζ hcard) (WeilConjectures.CurveTrace.Twist.rwβ_compat p d ℓ hℓ hζ hζℓ hcard)

end Pairing

end WeilConjectures.CurveTrace.Twist

end


