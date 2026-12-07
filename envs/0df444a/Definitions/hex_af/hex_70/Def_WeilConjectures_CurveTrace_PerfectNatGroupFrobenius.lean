-- Prove2me | Definitions.hex_af.hex_70.Def_WeilConjectures_CurveTrace_PerfectNatGroupFrobenius
-- name    : WeilConjectures_CurveTrace_PerfectNatGroupFrobenius
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:57:55.692353+00:00
-- url     : https://prove2.me/theorems/af70f183-97b7-5724-abda-80c78d105513
-- title:
--   The Frobenius endomorphism of the $\mathbb N$-indexed Godement complex of group-algebra modules of a sheaf pulled back to an algebraic closure of a finite field, and its two compatibilities
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $c\colon X\to\operatorname{Spec}k$ a morphism of schemes, $F$ an abelian sheaf on the small étale site of $X$ with $n\cdot\mathrm{id}_F=0$, $G$ a monoid and $\rho\colon G\to\operatorname{End}(F)$ a morphism of monoids. Let $\pi\colon X_{\bar k}\to X$ be the projection of the base change, $\tau$ the automorphism `Etale.tauSigma p c` of $X_{\bar k}$, and `descendedFrobeniusIso` the isomorphism $(\tau^{-1})^*\pi^*\cong\pi^*$. The sheaf $\pi^*F$ is killed by $n$ and carries the action of $G$ induced by $\rho$; its complex `Godement.Normalized.groupComplexNat` is the complex, indexed by $\mathbb N$, of $(\mathbb Z/n)[G]$-modules of global sections of its normalized Godement resolution.
--
--   - `natDescendedGroupFrobenius`: the endomorphism of this complex given by `Godement.groupNatPullbackCoefficient` for $\tau^{-1}$ and the component of `descendedFrobeniusIso` at $F$, that is, pullback along $\tau^{-1}$ followed by the map induced by $(\tau^{-1})^*\pi^*F\cong\pi^*F$.
--   - `natDescendedGroupFrobenius_forget_square`: under the identification `groupNatForgetIso` of the underlying complex of abelian groups with the complex of global sections of the Godement resolution, its underlying morphism corresponds to `natDescendedSectionsFrobenius p c F`.
--   - `natDescendedGroupFrobenius_extend`: its extension to degrees in $\mathbb Z$ is `descendedGroupFrobenius p c F n hF ρ`.
--
--   **Formalization Note.** $X$ is in universe $0$, $k$ and $G$ in `Type`; $G$ is only a monoid.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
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
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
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
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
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
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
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
import Mathlib.SetTheory.Cardinal.Finite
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_13.hex_e8.Def_WeilConjectures_CurveTrace_PerfectGeometricCoefficientDescent
import Definitions.hex_4d.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGeometricGroupFrobenius
import Definitions.hex_5a.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullback
import Definitions.hex_4c.hex_58.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullbackForget
import Definitions.hex_f7.hex_8b.Def_WeilConjectures_CurveTrace_PerfectGodementNatGroupCoefficientSquare
import Definitions.hex_8e.hex_73.Def_WeilConjectures_CurveTrace_PerfectNatFrobeniusCoefficientNaturality
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_13.hex_e3.Def_WeilConjectures_Etale_GeometricFrobeniusFactorization
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

def _root_.WeilConjectures.CurveTrace.natDescendedGroupFrobenius : End (WeilConjectures.CurveTrace.Godement.Normalized.groupComplexNat
    (WeilConjectures.Etale.geom c) (WeilConjectures.CurveTrace.descendedCoefficient c F) n (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF)
      (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ)) :=
  WeilConjectures.CurveTrace.Godement.groupNatPullbackCoefficient (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.descendedCoefficient c F) n
    (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF) (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF)
    (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ) (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ)
    ((WeilConjectures.CurveTrace.descendedFrobeniusIso p c).hom.app F)
    (fun g => ((WeilConjectures.CurveTrace.descendedFrobeniusIso p c).hom.naturality (ρ g)).symm)

set_option maxHeartbeats 800000 in
theorem _root_.WeilConjectures.CurveTrace.natDescendedGroupFrobenius_forget_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.natDescendedGroupFrobenius p c F n hF ρ) ≫
        (WeilConjectures.CurveTrace.Godement.groupNatForgetIso (WeilConjectures.Etale.geom c) (WeilConjectures.CurveTrace.descendedCoefficient c F) n
          (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF) (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ)).hom =
    (WeilConjectures.CurveTrace.Godement.groupNatForgetIso (WeilConjectures.Etale.geom c) (WeilConjectures.CurveTrace.descendedCoefficient c F) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF) (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ)).hom ≫
        WeilConjectures.CurveTrace.natDescendedSectionsFrobenius p c F := by
  exact WeilConjectures.CurveTrace.Godement.groupNatPullbackCoefficient_forget_square (inv (WeilConjectures.Etale.tauSigma p c))
    (WeilConjectures.CurveTrace.descendedCoefficient c F) n (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF)
    (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF) (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ)
    (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ) ((WeilConjectures.CurveTrace.descendedFrobeniusIso p c).hom.app F)
    (fun g => ((WeilConjectures.CurveTrace.descendedFrobeniusIso p c).hom.naturality (ρ g)).symm)

theorem _root_.WeilConjectures.CurveTrace.natDescendedGroupFrobenius_extend :
    extendMap (WeilConjectures.CurveTrace.natDescendedGroupFrobenius p c F n hF ρ) ComplexShape.embeddingUpNat =
      WeilConjectures.CurveTrace.descendedGroupFrobenius p c F n hF ρ := by
  change extendMap
    (WeilConjectures.CurveTrace.Godement.groupNatPullback (inv (WeilConjectures.Etale.tauSigma p c)) (WeilConjectures.CurveTrace.descendedCoefficient c F) n
      (WeilConjectures.CurveTrace.descendedCoefficientKilled c F n hF) (WeilConjectures.CurveTrace.descendedCoefficientAction c F ρ) ≫ _)
        ComplexShape.embeddingUpNat = _
  rw [extendMap_comp]
  rfl

end WeilConjectures.CurveTrace

end


