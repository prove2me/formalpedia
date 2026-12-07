-- Prove2me | Definitions.hex_fc.hex_8e.Def_WeilConjectures_CurveTrace_TracePointStalk
-- name    : WeilConjectures_CurveTrace_TracePointStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:06.989629+00:00
-- url     : https://prove2.me/theorems/fc8e0438-2809-5be2-9809-ce45562afe32
-- title:
--   The action on a stalk of an automorphism of the spectrum of the field of a geometric point, and stalks of torsion sheaves as $\mathbb Z/n$-modules
-- statement:
--   Let $X$ be a scheme, $\Omega$ a separably closed field and $s\colon\operatorname{Spec}\Omega\to X$ a geometric point. Sheaves are abelian sheaves on small étale sites and $F_s$ is the stalk at $s$.
--
--   - `galAct`: for a morphism $\varphi\colon\operatorname{Spec}\Omega\to\operatorname{Spec}\Omega$ with $\varphi\,;s=s$ and a sheaf $F$, the endomorphism of $F_s$ obtained from the identification of the stalks at $s$ and at $\varphi\,;s$.
--   - `galActInv`: the endomorphism in the opposite direction.
--   - `galAct_galActInv`, `galActInv_galAct`: the two are mutually inverse.
--   - `isIso_galAct`: `galAct` is an isomorphism. Registered as an instance.
--   - `stalkModule`: for a sheaf $T$ with $n\cdot\mathrm{id}_T=0$, the stalk $T_s$ as a $\mathbb Z/n$-module.
--   - `stalkLin`: a morphism of abelian groups between stalks of two sheaves killed by $n$ (possibly on different schemes and at different points), as a $\mathbb Z/n$-linear map.
--   - `stalkLinEquiv`: the same for an isomorphism, as a $\mathbb Z/n$-linear isomorphism.
--
--   **Formalization Note.** Schemes and fields are in universe $0$, stalks in universe $1$. A local instance records that the stalk functor is additive. The file does not state that `galAct` is multiplicative in $\varphi$. The file also declares the local instance `fibreAdditiveTPS`, not named above.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
import Definitions.hex_6a.hex_9a.Def_WeilConjectures_CurveTrace_TorsionActionModules
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.EtalePointExtension

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {Ω K L : Type} [Field Ω] [IsSepClosed Ω] [Field K] [IsSepClosed K]
  [Field L] [IsSepClosed L]


def _root_.WeilConjectures.CurveTrace.EtalePointExtension.galAct (s : Spec (.of Ω) ⟶ X) (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s = s)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj F ⟶ (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s φ).hom.app F ≫ eqToHom (congrArg (fun s => (Scheme.pointSmallEtale s).sheafFiber.obj F) h)


def _root_.WeilConjectures.CurveTrace.EtalePointExtension.galActInv (s : Spec (.of Ω) ⟶ X) (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s = s)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj F ⟶ (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  eqToHom (congrArg (fun s => (Scheme.pointSmallEtale s).sheafFiber.obj F) h.symm) ≫
    (WeilConjectures.CurveTrace.EtalePointExtension.sheafIso s φ).inv.app F

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.galAct_galActInv (s : Spec (.of Ω) ⟶ X) (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s = s)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) : WeilConjectures.CurveTrace.EtalePointExtension.galAct s φ h F ≫ WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ h F = 𝟙 _ := by
  simp [WeilConjectures.CurveTrace.EtalePointExtension.galAct, WeilConjectures.CurveTrace.EtalePointExtension.galActInv]

theorem _root_.WeilConjectures.CurveTrace.EtalePointExtension.galActInv_galAct (s : Spec (.of Ω) ⟶ X) (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s = s)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) : WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ h F ≫ WeilConjectures.CurveTrace.EtalePointExtension.galAct s φ h F = 𝟙 _ := by
  simp [WeilConjectures.CurveTrace.EtalePointExtension.galAct, WeilConjectures.CurveTrace.EtalePointExtension.galActInv]

instance _root_.WeilConjectures.CurveTrace.EtalePointExtension.isIso_galAct (s : Spec (.of Ω) ⟶ X) (φ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : φ ≫ s = s)
    (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) : IsIso (WeilConjectures.CurveTrace.EtalePointExtension.galAct s φ h F) :=
  ⟨⟨WeilConjectures.CurveTrace.EtalePointExtension.galActInv s φ h F, WeilConjectures.CurveTrace.EtalePointExtension.galAct_galActInv s φ h F, WeilConjectures.CurveTrace.EtalePointExtension.galActInv_galAct s φ h F⟩⟩

local instance _root_.WeilConjectures.CurveTrace.EtalePointExtension.fibreAdditiveTPS {T : Scheme.{0}} {Ω' : Type} [Field Ω'] [IsSepClosed Ω']
    (s : Spec (.of Ω') ⟶ T) : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).Additive :=
  Functor.additive_of_preserves_binary_products _


def _root_.WeilConjectures.CurveTrace.EtalePointExtension.stalkModule (s : Spec (.of Ω) ⟶ X) (T : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (n : ℕ)
    (hT : n • 𝟙 T = 0) : ModuleCat.{1} (ZMod n) :=
  letI := WeilConjectures.CurveTrace.TorsionActions.coefficientModule n ((WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj T)
    (WeilConjectures.CurveTrace.TorsionActions.throughKilled (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)) n T hT)
  ModuleCat.of (ZMod n) (ToType ((WeilConjectures.Etale.sf (Scheme.pointSmallEtale s)).obj T))


def _root_.WeilConjectures.CurveTrace.EtalePointExtension.stalkLin {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂] {X₁ X₂ : Scheme.{0}}
    {s₁ : Spec (.of Ω₁) ⟶ X₁} {s₂ : Spec (.of Ω₂) ⟶ X₂} {T₁ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₁}
    {T₂ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₂} (n : ℕ) (h₁ : n • 𝟙 T₁ = 0) (h₂ : n • 𝟙 T₂ = 0)
    (φ : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ⟶ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂) :
    WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₁ T₁ n h₁ →ₗ[ZMod n] WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₂ T₂ n h₂ := by
  let b : WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₁ T₁ n h₁ →+ WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₂ T₂ n h₂ := φ.hom
  exact { toAddHom := b, map_smul' := ZMod.map_smul b }


def _root_.WeilConjectures.CurveTrace.EtalePointExtension.stalkLinEquiv {Ω₁ Ω₂ : Type} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]
    {X₁ X₂ : Scheme.{0}} {s₁ : Spec (.of Ω₁) ⟶ X₁} {s₂ : Spec (.of Ω₂) ⟶ X₂}
    {T₁ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₁} {T₂ : FiniteFields.Etale.SmallEtaleAbelianSheaf X₂} (n : ℕ) (h₁ : n • 𝟙 T₁ = 0)
    (h₂ : n • 𝟙 T₂ = 0)
    (e : (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₁)).obj T₁ ≅ (WeilConjectures.Etale.sf (Scheme.pointSmallEtale s₂)).obj T₂) :
    WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₁ T₁ n h₁ ≃ₗ[ZMod n] WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₂ T₂ n h₂ := by
  let b : WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₁ T₁ n h₁ ≃+ WeilConjectures.CurveTrace.EtalePointExtension.stalkModule s₂ T₂ n h₂ := e.addCommGroupIsoToAddEquiv
  exact { toAddEquiv := b, map_smul' := ZMod.map_smul b.toAddMonoidHom }

end WeilConjectures.CurveTrace.EtalePointExtension

end


