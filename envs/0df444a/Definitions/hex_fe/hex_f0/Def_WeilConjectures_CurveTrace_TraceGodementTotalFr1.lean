-- Prove2me | Definitions.hex_fe.hex_f0.Def_WeilConjectures_CurveTrace_TraceGodementTotalFr1
-- name    : WeilConjectures_CurveTrace_TraceGodementTotalFr1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:57.593981+00:00
-- url     : https://prove2.me/theorems/fef01453-eea5-5f75-b0c2-a4bb6c4529d8
-- title:
--   The endomorphism of a double complex of sections induced by a pullback-type natural transformation and a map of double complexes
-- statement:
--   Let $\mathcal C_0$, $\mathcal D_0$ be preadditive categories with finite biproducts, $\Gamma\colon\mathcal C_0\to\mathcal D_0$ and $S\colon\mathcal C_0\to\mathcal C_0$ additive functors and $\varepsilon\colon\Gamma\to S\,;\Gamma$ a natural transformation. For a double complex $B$ in $\mathcal C_0$ (both directions indexed by $\mathbb Z$), write $\Gamma(B)$, $S(B)$ for the double complexes obtained termwise.
--
--   - `totalFrBicomplex`: for a morphism of double complexes $\psi\colon S(B)\to B$, the endomorphism of $\Gamma(B)$ given by $\varepsilon$ termwise followed by $\Gamma(\psi)$.
--   - `totalFrBicomplex_f_f`: its component in bidegree $(i,j)$ is $\varepsilon_{B^{i,j}}$ followed by $\Gamma(\psi^{i,j})$.
--   - `totalFrBicomplex_naturality`: if $f\colon B\to B'$ satisfies $S(f)\,;\psi'=\psi\,;f$, then $\Gamma(f)$ commutes with the two endomorphisms.
--   - `totalFr_total_map_square`: for double complexes $A$, $B$ having total complexes, a morphism $g\colon A\to B$ and endomorphisms $x$ of $A$, $y$ of $B$ with $g\,;y=x\,;g$, the induced maps on total complexes satisfy the same relation.
--
--   **Formalization Note.** The file declares further variables (a finite field, a scheme over it with an open immersion, and several additive functors) that these statements do not use. Here $u\,;v$ denotes $u$ followed by $v$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsOpenImmersion j]` is not a hypothesis of `totalFrBicomplex_f_f`; `[HasFiniteBiproducts C₀]` is not a hypothesis of `totalFrBicomplex`; `[HasFiniteBiproducts D₀]` is not a hypothesis of `totalFrBicomplex`.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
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
import Mathlib.Tactic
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
import Definitions.hex_0e.hex_03.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartTotalFiniteFunctorBasic
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace WeilConjectures.CurveTrace.Trace


set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

section TotalFrAbstract

open ResolutionChart.TotalFiniteFunctor

variable {C₀ D₀ : Type*} [Category* C₀] [Category* D₀] [Preadditive C₀] [Preadditive D₀]
  [HasFiniteBiproducts C₀] [HasFiniteBiproducts D₀]
  (Γ : C₀ ⥤ D₀) (S : C₀ ⥤ C₀) [Γ.Additive] [S.Additive] (ε : Γ ⟶ S ⋙ Γ)


def _root_.WeilConjectures.CurveTrace.Trace.totalFrBicomplex (B : HomologicalComplex₂ C₀ (.up ℤ) (.up ℤ)) (ψ : WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapped S B ⟶ B) :
    WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapped Γ B ⟶ WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapped Γ B :=
  (NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex ε (.up ℤ)) (.up ℤ)).app B ≫
    (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex Γ).map ψ

lemma _root_.WeilConjectures.CurveTrace.Trace.totalFrBicomplex_f_f (B : HomologicalComplex₂ C₀ (.up ℤ) (.up ℤ)) (ψ : WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapped S B ⟶ B)
    (i j : ℤ) :
    ((WeilConjectures.CurveTrace.Trace.totalFrBicomplex Γ S ε B ψ).f i).f j = ε.app ((B.X i).X j) ≫ Γ.map ((ψ.f i).f j) :=
  rfl


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFrBicomplex_naturality {B B' : HomologicalComplex₂ C₀ (.up ℤ) (.up ℤ)} (f : B ⟶ B')
    (ψ : WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapped S B ⟶ B) (ψ' : WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapped S B' ⟶ B')
    (h : (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex S).map f ≫ ψ' = ψ ≫ f) :
    (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex Γ).map f ≫ WeilConjectures.CurveTrace.Trace.totalFrBicomplex Γ S ε B' ψ' =
      WeilConjectures.CurveTrace.Trace.totalFrBicomplex Γ S ε B ψ ≫ (WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex Γ).map f := by
  apply HomologicalComplex.hom_ext
  intro i
  apply HomologicalComplex.hom_ext
  intro j
  have hij : (((WeilConjectures.CurveTrace.ResolutionChart.TotalFiniteFunctor.mapBicomplex S).map f ≫ ψ').f i).f j = ((ψ ≫ f).f i).f j := by rw [h]
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hij
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, WeilConjectures.CurveTrace.Trace.totalFrBicomplex_f_f,
    Category.assoc]
  rw [ε.naturality_assoc, Functor.comp_map]
  simp only [← Functor.map_comp, hij]

end TotalFrAbstract

section TotalFrForgetAbstract

variable {𝒮 𝒜 M₀ A₀ : Type*} [Category* 𝒮] [Category* 𝒜] [Category* M₀] [Category* A₀]
  [Preadditive 𝒮] [Preadditive 𝒜] [Preadditive M₀] [Preadditive A₀]
  (φ : 𝒮 ⥤ 𝒜) (ΓΛ : 𝒮 ⥤ M₀) (Γ : 𝒜 ⥤ A₀) (f₂ : M₀ ⥤ A₀) (σΛ : 𝒮 ⥤ 𝒮) (σ' : 𝒜 ⥤ 𝒜)
  [φ.Additive] [ΓΛ.Additive] [Γ.Additive] [f₂.Additive] [σΛ.Additive] [σ'.Additive]

end TotalFrForgetAbstract

section TotalFrConjAbstract

variable {C₁ : Type*} [Category* C₁] [Preadditive C₁]


lemma _root_.WeilConjectures.CurveTrace.Trace.totalFr_total_map_square {C₁ : Type*} [Category* C₁] [Preadditive C₁]
    {A B : HomologicalComplex₂ C₁ (.up ℤ) (.up ℤ)} [A.HasTotal (.up ℤ)] [B.HasTotal (.up ℤ)]
    (g : A ⟶ B) (x : A ⟶ A) (y : B ⟶ B) (h : g ≫ y = x ≫ g) :
    HomologicalComplex₂.total.map g (.up ℤ) ≫ HomologicalComplex₂.total.map y (.up ℤ) =
      HomologicalComplex₂.total.map x (.up ℤ) ≫ HomologicalComplex₂.total.map g (.up ℤ) := by
  rw [← HomologicalComplex₂.total.map_comp, h, HomologicalComplex₂.total.map_comp]

end TotalFrConjAbstract

section TotalFrBetaAbstract

end TotalFrBetaAbstract

end WeilConjectures.CurveTrace.Trace

end


