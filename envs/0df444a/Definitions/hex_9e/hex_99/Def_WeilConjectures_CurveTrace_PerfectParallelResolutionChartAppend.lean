-- Prove2me | Definitions.hex_9e.hex_99.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartAppend
-- name    : WeilConjectures_CurveTrace_PerfectParallelResolutionChartAppend
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:41.82155+00:00
-- url     : https://prove2.me/theorems/9e99ceff-8b5a-51d7-b2e0-863469bfdb7b
-- title:
--   Appending one term to a complex representing the cone of a map from a sheaf in degree $b$: a complex representing the original complex
-- statement:
--   Let $X$ be a scheme and $n$ a natural number. `Sheaves X n` is the abelian category of sheaves of $\mathbb Z/n$-modules on the small étale site of $X$; complexes are cochain complexes in it indexed by $\mathbb Z$, and $Q$ is the localization functor to the derived category. For an étale $X$-scheme $U$, the generator of $U$ is the free sheaf of $\mathbb Z/n$-modules on $U$ (`coefficientGenerator U n`). Let $C$ be a complex, $b$ an integer, $F$ a sheaf, $u\colon F[-b]\to C$ a morphism from the complex with $F$ in degree $b$, $P$ a complex with $P^i=0$ for $i>b-1$, and $e\colon Q(P)\cong Q(\operatorname{cone}(u))$ an isomorphism in the derived category.
--
--   - `nativeTriangleFirstIso`: for two distinguished triangles in the derived category with isomorphisms between their second and third vertices commuting with the second maps, a chosen isomorphism between their first vertices.
--   - `originalConeTriangle`: the image in the derived category of the mapping cone triangle of $u$.
--   - `connectingTargetIso`: the isomorphism between the shift by $1$ of $Q(F[-b])$ and $Q(F[-(b-1)])$.
--   - `appendConnecting`: the morphism $Q(P)\to Q(F[-(b-1)])$ obtained from $e$ and the connecting morphism of the cone triangle.
--   - `appendDifferential`: a morphism of complexes $P\to F[-(b-1)]$ representing it; `appendDifferential_Q` states this.
--   - `appendedComplex`: the mapping cocone of `appendDifferential`.
--   - `appendedComparison`: an isomorphism $Q(\text{appendedComplex})\cong Q(C)$ in the derived category.
--   - `appendedTermIso`: the term of degree $i$ of the appended complex is isomorphic to $P^i\oplus(F[-(b-1)])^{i-1}$.
--   - `appendedComplex_strictlyLE`, `appendedComplex_strictlyGE`: the appended complex is zero above degree $b$, and zero below degree $a$ if $P$ is and $a\le b$. All declarations are in the namespace `ResolutionChart`.
--
--   **Formalization Note.** Schemes are in universe $0$. A local instance provides binary biproducts in `Sheaves X n`. The isomorphisms are chosen, not canonical. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[P.IsStrictlyLE (b - 1)]` is not a hypothesis of `originalConeTriangle`, `connectingTargetIso`, `appendConnecting`. The file also declares the local instance `appendBinaryBiproducts`, not named above.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_a0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficients
import Definitions.hex_78.hex_d5.Def_WeilConjectures_CurveTrace_PerfectParallelResolutionChartSingleRoof
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ResolutionChart

open CoefficientComplex.Coefficients HomologicalComplex CochainComplex Pretriangulated

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {n : ℕ}

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

local instance _root_.WeilConjectures.CurveTrace.ResolutionChart.appendBinaryBiproducts : HasBinaryBiproducts (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) := Abelian.hasBinaryBiproducts


def _root_.WeilConjectures.CurveTrace.ResolutionChart.nativeTriangleFirstIso (T₁ T₂ : Triangle (DerivedCategory (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)))
    (h₁ : T₁ ∈ distTriang _) (h₂ : T₂ ∈ distTriang _)
    (e₂ : T₁.obj₂ ≅ T₂.obj₂) (e₃ : T₁.obj₃ ≅ T₂.obj₃)
    (comm : T₁.mor₂ ≫ e₃.hom = e₂.hom ≫ T₂.mor₂) : T₁.obj₁ ≅ T₂.obj₁ := by
  let h := complete_distinguished_triangle_morphism₁ T₁ T₂ h₁ h₂ e₂.hom e₃.hom comm
  let a : T₁.obj₁ ⟶ T₂.obj₁ := h.choose
  have ha := h.choose_spec.1
  have hc := h.choose_spec.2
  let f : T₁ ⟶ T₂ :=
    { hom₁ := a, hom₂ := e₂.hom, hom₃ := e₃.hom, comm₁ := ha, comm₂ := comm, comm₃ := hc }
  haveI : IsIso f.hom₁ := isIso₁_of_isIso₂₃ f h₁ h₂
    (by change IsIso e₂.hom; infer_instance) (by change IsIso e₃.hom; infer_instance)
  exact asIso f.hom₁

variable (C : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) (b : ℤ) (F : WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)
  (u : (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) b).obj F ⟶ C)
  (P : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ) [P.IsStrictlyLE (b - 1)]
  (e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (mappingCone u))


def _root_.WeilConjectures.CurveTrace.ResolutionChart.originalConeTriangle : Triangle (DerivedCategory (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)) :=
  DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle u)


def _root_.WeilConjectures.CurveTrace.ResolutionChart.connectingTargetIso :
    (DerivedCategory.Q.obj ((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) b).obj F))⟦(1 : ℤ)⟧ ≅
      DerivedCategory.Q.obj ((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F) :=
  ((DerivedCategory.singleFunctors (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n)).shiftIso 1 (b - 1) b (by omega)).app F


def _root_.WeilConjectures.CurveTrace.ResolutionChart.appendConnecting : DerivedCategory.Q.obj P ⟶
    DerivedCategory.Q.obj ((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F) :=
  e.hom ≫ (WeilConjectures.CurveTrace.ResolutionChart.originalConeTriangle C b F u).mor₃ ≫ (WeilConjectures.CurveTrace.ResolutionChart.connectingTargetIso b F).hom


def _root_.WeilConjectures.CurveTrace.ResolutionChart.appendDifferential : P ⟶ (single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F :=
  WeilConjectures.CurveTrace.ResolutionChart.singleChainLift P (b - 1) F (WeilConjectures.CurveTrace.ResolutionChart.appendConnecting C b F u P e)

@[simp] theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.appendDifferential_Q : DerivedCategory.Q.map (WeilConjectures.CurveTrace.ResolutionChart.appendDifferential C b F u P e) =
    WeilConjectures.CurveTrace.ResolutionChart.appendConnecting C b F u P e := WeilConjectures.CurveTrace.ResolutionChart.singleChainLift_Q _ _ _ _


def _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedComplex : CochainComplex (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) ℤ :=
  mappingCocone (WeilConjectures.CurveTrace.ResolutionChart.appendDifferential C b F u P e)


def _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedComparison : DerivedCategory.Q.obj (WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e) ≅
    DerivedCategory.Q.obj C := by
  let T₁ := DerivedCategory.Q.mapTriangle.obj (mappingCocone.triangle (WeilConjectures.CurveTrace.ResolutionChart.appendDifferential C b F u P e))
  let T₂ := (WeilConjectures.CurveTrace.ResolutionChart.originalConeTriangle C b F u).rotate
  have h₁ : T₁ ∈ distTriang _ := DerivedCategory.mappingCocone_triangle_distinguished _
  have h₂ : T₂ ∈ distTriang _ :=
    rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished u)
  have comm : T₁.mor₂ ≫ (WeilConjectures.CurveTrace.ResolutionChart.connectingTargetIso b F).inv = e.hom ≫ T₂.mor₂ := by
    change DerivedCategory.Q.map (WeilConjectures.CurveTrace.ResolutionChart.appendDifferential C b F u P e) ≫
      (WeilConjectures.CurveTrace.ResolutionChart.connectingTargetIso b F).inv = e.hom ≫ (WeilConjectures.CurveTrace.ResolutionChart.originalConeTriangle C b F u).mor₃
    rw [WeilConjectures.CurveTrace.ResolutionChart.appendDifferential_Q]
    simp only [WeilConjectures.CurveTrace.ResolutionChart.appendConnecting, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact WeilConjectures.CurveTrace.ResolutionChart.nativeTriangleFirstIso T₁ T₂ h₁ h₂ e (WeilConjectures.CurveTrace.ResolutionChart.connectingTargetIso b F).symm comm


def _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedTermIso (i : ℤ) : (WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e).X i ≅
    P.X i ⊞ ((single (WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.Sheaves X n) (ComplexShape.up ℤ) (b - 1)).obj F).X (i - 1) :=
  shiftFunctorObjXIso (mappingCone (WeilConjectures.CurveTrace.ResolutionChart.appendDifferential C b F u P e)) (-1) i (i - 1) (by omega) ≪≫
    homotopyCofiber.XIsoBiprod (WeilConjectures.CurveTrace.ResolutionChart.appendDifferential C b F u P e) (i - 1) i (by change i - 1 + 1 = i; omega)


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_strictlyLE : (WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e).IsStrictlyLE b := by
  rw [isStrictlyLE_iff]
  intro i hi
  apply IsZero.of_iso _ (WeilConjectures.CurveTrace.ResolutionChart.appendedTermIso C b F u P e i)
  rw [biprod_isZero_iff]
  exact ⟨P.isZero_of_isStrictlyLE (b - 1) i (by omega),
    isZero_single_obj_X _ _ _ _ (by omega)⟩


theorem _root_.WeilConjectures.CurveTrace.ResolutionChart.appendedComplex_strictlyGE (a : ℤ) [P.IsStrictlyGE a] (hab : a ≤ b) :
    (WeilConjectures.CurveTrace.ResolutionChart.appendedComplex C b F u P e).IsStrictlyGE a := by
  rw [isStrictlyGE_iff]
  intro i hi
  apply IsZero.of_iso _ (WeilConjectures.CurveTrace.ResolutionChart.appendedTermIso C b F u P e i)
  rw [biprod_isZero_iff]
  exact ⟨P.isZero_of_isStrictlyGE a i hi, isZero_single_obj_X _ _ _ _ (by omega)⟩

end WeilConjectures.CurveTrace.ResolutionChart

end


