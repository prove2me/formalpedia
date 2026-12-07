-- Prove2me | Definitions.hex_5d.hex_69.Def_WeilConjectures_TraceFormula_GlueAlg
-- name    : WeilConjectures_TraceFormula_GlueAlg
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:50.812437+00:00
-- url     : https://prove2.me/theorems/5d690162-76b5-513b-8129-e3403f4a1912
-- title:
--   Complexes of $\mathbb Z/n$-modules from $n$-torsion complexes of abelian groups and from matrix complexes, with comparison maps and homotopies
-- statement:
--   Let $n$ be a natural number. Complexes are cochain complexes indexed by $\mathbb Z$; abelian groups and modules are in universe $1$.
--
--   From abelian groups to modules:
--
--   - `liftAb`: for a complex $K$ of abelian groups all of whose elements are killed by $n$, the same complex regarded as a complex of $\mathbb Z/n$-modules; `liftAbMap` is the induced map on a morphism of such complexes.
--   - `forgetLiftAbIso`: the complex of abelian groups underlying `liftAb K` is isomorphic to $K$ (with identity components).
--   - `downEquiv`: an additive isomorphism between two $\mathbb Z/n$-modules is $\mathbb Z/n$-linear.
--
--   From matrices to modules, for a commutative ring $R$ and a matrix complex $C$ of ranks $r$ (matrices $d_i$ of size $r(i+1)\times r(i)$ with $d_{i+1}d_i=0$):
--
--   - `ulin`, `ulin_apply`, `ulin_mul`: the linear map between universe lifts of $R^a$ and $R^b$ defined by a matrix, and its compatibility with products.
--   - `matX`, `matD`, `matZ`: the complex with term $R^{r(i)}$ in degree $i\ge0$, zero in negative degrees, and differentials given by the $d_i$; `matZ_d_ofNat`, `matZ_d_ofNat'`, `matZ_d_negSucc`, `matZ_isZero_negSucc` describe its differentials and terms.
--   - `matZ_finite`, `matZ_free`, `matZ_projective`: its terms are finite, free and projective. Registered as instances.
--   - `matEndo`: the endomorphism of `matZ C` defined by an endomorphism $(\varphi_i)$ of the matrix complex.
--
--   Comparison, for $R=\mathbb Z/n$:
--
--   - `matToLift`: the morphism `matZ C` $\to$ `liftAb K` defined by a chain map $u$ from the complex of modules of $C$ to the $\mathbb N$-indexed complex of the non-negative part of $K$.
--   - `htpHomAux`, `htpHom`, `htpHom_succ`: the degree $-1$ maps defined by a family $s$ of linear maps.
--   - `homotopyOfHtp`: if an endomorphism $\Phi$ of $K$ and an endomorphism $\varphi$ of $C$ satisfy $\Phi\circ u=u\circ\varphi+(ds+sd)$ degreewise, a homotopy between `matToLift u` followed by `liftAbMap Φ` and `matEndo φ` followed by `matToLift u`. All declarations are in the namespace `TraceFormula.Glue`.
--
--   **Formalization Note.** The negative terms of `matZ` are the zero module `PUnit`.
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
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Lam

section LiftAb

variable {n : ℕ}


def _root_.WeilConjectures.TraceFormula.Glue.liftAb (K : CochainComplex Ab.{1} ℤ) (hK : ∀ (q : ℤ) (x : K.X q), n • x = 0) :
    CochainComplex (ModuleCat.{1} (ZMod n)) ℤ where
  X q := letI := AddCommGroup.zmodModule (hK q); ModuleCat.of (ZMod n) (K.X q)
  d i j := letI := AddCommGroup.zmodModule (hK i); letI := AddCommGroup.zmodModule (hK j)
    ModuleCat.ofHom ((K.d i j).hom.toZModLinearMap n)
  shape i j hij := by
    let := AddCommGroup.zmodModule (hK i); let := AddCommGroup.zmodModule (hK j)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f ↦ f.hom x) (K.shape i j hij)
  d_comp_d' i j k _ _ := by
    let := AddCommGroup.zmodModule (hK i); let := AddCommGroup.zmodModule (hK k)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact WeilConjectures.TraceFormula.Lam.ab_d_d_apply K i j k x


def _root_.WeilConjectures.TraceFormula.Glue.liftAbMap {K K' : CochainComplex Ab.{1} ℤ} {hK : ∀ (q : ℤ) (x : K.X q), n • x = 0}
    {hK' : ∀ (q : ℤ) (x : K'.X q), n • x = 0} (Φ : K ⟶ K') : WeilConjectures.TraceFormula.Glue.liftAb K hK ⟶ WeilConjectures.TraceFormula.Glue.liftAb K' hK' where
  f q := letI := AddCommGroup.zmodModule (hK q); letI := AddCommGroup.zmodModule (hK' q)
    ModuleCat.ofHom ((Φ.f q).hom.toZModLinearMap n)
  comm' i j _ := by
    ext x : 2
    exact WeilConjectures.TraceFormula.Lam.hom_comm_apply Φ i j x

end LiftAb

section Mat

variable {R : Type} [CommRing R] {r : ℕ → ℕ} (C : WeilConjectures.TraceFormula.MatCx R r)


abbrev _root_.WeilConjectures.TraceFormula.Glue.ulin {a b : ℕ} (A : Matrix (Fin b) (Fin a) R) :
    ULift.{1} (Fin a → R) →ₗ[R] ULift.{1} (Fin b → R) :=
  ULift.moduleEquiv.symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ ULift.moduleEquiv.toLinearMap

lemma _root_.WeilConjectures.TraceFormula.Glue.ulin_apply {a b : ℕ} (A : Matrix (Fin b) (Fin a) R) (x : ULift.{1} (Fin a → R)) :
    WeilConjectures.TraceFormula.Glue.ulin A x = ULift.up (A *ᵥ x.down) := rfl

lemma _root_.WeilConjectures.TraceFormula.Glue.ulin_mul {a b c : ℕ} (A : Matrix (Fin c) (Fin b) R) (B : Matrix (Fin b) (Fin a) R) :
    WeilConjectures.TraceFormula.Glue.ulin (A * B) = WeilConjectures.TraceFormula.Glue.ulin A ∘ₗ WeilConjectures.TraceFormula.Glue.ulin B := by
  ext x : 1
  change ULift.up ((A * B) *ᵥ x.down) = ULift.up (A *ᵥ (B *ᵥ x.down))
  rw [Matrix.mulVec_mulVec]


def _root_.WeilConjectures.TraceFormula.Glue.matX (R : Type) [CommRing R] (r : ℕ → ℕ) : ℤ → ModuleCat.{1} R
  | .ofNat i => ModuleCat.of R (ULift.{1} (Fin (r i) → R))
  | .negSucc _ => ModuleCat.of R PUnit.{2}


def _root_.WeilConjectures.TraceFormula.Glue.matD : ∀ q : ℤ, WeilConjectures.TraceFormula.Glue.matX R r q ⟶ WeilConjectures.TraceFormula.Glue.matX R r (q + 1)
  | .ofNat i => ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d i))
  | .negSucc _ => 0


def _root_.WeilConjectures.TraceFormula.Glue.matZ : CochainComplex (ModuleCat.{1} R) ℤ :=
  CochainComplex.of (WeilConjectures.TraceFormula.Glue.matX R r) (WeilConjectures.TraceFormula.Glue.matD C) fun q ↦ by
    cases q with
    | ofNat i =>
      change ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d i)) ≫ ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d (i + 1))) = 0
      rw [← ModuleCat.ofHom_comp, ← WeilConjectures.TraceFormula.Glue.ulin_mul, C.d_d]
      ext x : 2
      simp only [WeilConjectures.TraceFormula.Glue.ulin_apply, Matrix.zero_mulVec, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      rfl
    | negSucc k =>
      change 0 ≫ _ = 0
      exact zero_comp

lemma _root_.WeilConjectures.TraceFormula.Glue.matZ_d_ofNat (i : ℕ) :
    (WeilConjectures.TraceFormula.Glue.matZ C).d (Int.ofNat i) (Int.ofNat i + 1) = ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d i)) :=
  CochainComplex.of_d _ _ (Int.ofNat i)

lemma _root_.WeilConjectures.TraceFormula.Glue.matZ_d_ofNat' (i : ℕ) :
    (WeilConjectures.TraceFormula.Glue.matZ C).d (Int.ofNat i) (Int.ofNat (i + 1)) = ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d i)) :=
  CochainComplex.of_d _ _ (Int.ofNat i)

lemma _root_.WeilConjectures.TraceFormula.Glue.matZ_d_negSucc (k : ℕ) (j : ℤ) : (WeilConjectures.TraceFormula.Glue.matZ C).d (Int.negSucc k) j = 0 := by
  by_cases h : Int.negSucc k + 1 = j
  · subst h
    exact CochainComplex.of_d _ _ (Int.negSucc k)
  · exact (WeilConjectures.TraceFormula.Glue.matZ C).shape _ _ h

instance _root_.WeilConjectures.TraceFormula.Glue.matZ_finite (q : ℤ) : Module.Finite R ((WeilConjectures.TraceFormula.Glue.matZ C).X q) := by
  cases q with
  | ofNat i => change Module.Finite R (ULift.{1} (Fin (r i) → R)); infer_instance
  | negSucc k => change Module.Finite R PUnit.{2}; infer_instance

instance _root_.WeilConjectures.TraceFormula.Glue.matZ_free (q : ℤ) : Module.Free R ((WeilConjectures.TraceFormula.Glue.matZ C).X q) := by
  cases q with
  | ofNat i => change Module.Free R (ULift.{1} (Fin (r i) → R)); infer_instance
  | negSucc k => change Module.Free R PUnit.{2}; infer_instance

instance _root_.WeilConjectures.TraceFormula.Glue.matZ_projective (q : ℤ) : Module.Projective R ((WeilConjectures.TraceFormula.Glue.matZ C).X q) :=
  Module.Projective.of_free

lemma _root_.WeilConjectures.TraceFormula.Glue.matZ_isZero_negSucc (k : ℕ) : IsZero ((WeilConjectures.TraceFormula.Glue.matZ C).X (Int.negSucc k)) := by
  change IsZero (ModuleCat.of R PUnit.{2})
  exact ModuleCat.isZero_of_subsingleton _

variable {C}


def _root_.WeilConjectures.TraceFormula.Glue.matEndo {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ) : WeilConjectures.TraceFormula.Glue.matZ C ⟶ WeilConjectures.TraceFormula.Glue.matZ C :=
  CochainComplex.ofHom
    (fun q ↦ match q with
      | .ofNat i => ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (φ i))
      | .negSucc _ => 0) fun q ↦ by
    cases q with
    | ofNat i =>
      rw [WeilConjectures.TraceFormula.Glue.matZ_d_ofNat]
      change ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (φ i)) ≫ ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d i)) =
        ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (C.d i)) ≫ ModuleCat.ofHom (WeilConjectures.TraceFormula.Glue.ulin (φ (i + 1)))
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← WeilConjectures.TraceFormula.Glue.ulin_mul, ← WeilConjectures.TraceFormula.Glue.ulin_mul, hφ i]
    | negSucc k =>
      rw [WeilConjectures.TraceFormula.Glue.matZ_d_negSucc, zero_comp]
      exact (WeilConjectures.TraceFormula.Glue.matZ_isZero_negSucc C k).eq_of_src _ _

end Mat

section ToLift

variable {n : ℕ} {r : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx (ZMod n) r} {K : CochainComplex Ab.{1} ℤ}
  {hK : ∀ (q : ℤ) (x : K.X q), n • x = 0}


def _root_.WeilConjectures.TraceFormula.Glue.matToLift (u : ∀ i, C.toCx.X i →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i)
    (hu : WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q) u) : WeilConjectures.TraceFormula.Glue.matZ C ⟶ WeilConjectures.TraceFormula.Glue.liftAb K hK where
  f q := match q with
    | .ofNat i =>
      letI := AddCommGroup.zmodModule (hK (Int.ofNat i))
      ModuleCat.ofHom (Y := K.X (Int.ofNat i))
        ((u i).comp (ULift.moduleEquiv : ULift.{1} (Fin (r i) → ZMod n) ≃ₗ[ZMod n] _).toLinearMap)
    | .negSucc _ => 0
  comm' i j hij := by
    change i + 1 = j at hij
    subst hij
    cases i with
    | ofNat i =>
      rw [WeilConjectures.TraceFormula.Glue.matZ_d_ofNat]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hu i x.down).symm
    | negSucc k =>
      rw [WeilConjectures.TraceFormula.Glue.matZ_d_negSucc, zero_comp]
      exact (WeilConjectures.TraceFormula.Glue.matZ_isZero_negSucc C k).eq_of_src _ _

end ToLift

section QIso

variable {n : ℕ} {r : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx (ZMod n) r} {K : CochainComplex Ab.{1} ℤ}
  {hK : ∀ (q : ℤ) (x : K.X q), n • x = 0}


def _root_.WeilConjectures.TraceFormula.Glue.forgetLiftAbIso :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (WeilConjectures.TraceFormula.Glue.liftAb K hK) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun _ _ _ ↦ rfl


def _root_.WeilConjectures.TraceFormula.Glue.downEquiv {M : Type} [AddCommGroup M] [Module (ZMod n) M] {M' : Type 1} [AddCommGroup M']
    [Module (ZMod n) M'] (e : M' ≃+ M) : M' ≃ₗ[ZMod n] M :=
  { e with map_smul' := fun c x ↦ ZMod.map_smul e.toAddMonoidHom c x }

end QIso

section Htp

variable {n : ℕ} {r : ℕ → ℕ} {C : WeilConjectures.TraceFormula.MatCx (ZMod n) r} {K : CochainComplex Ab.{1} ℤ}
  {hK : ∀ (q : ℤ) (x : K.X q), n • x = 0}


def _root_.WeilConjectures.TraceFormula.Glue.htpHomAux (s : ∀ i, C.toCx.X (i + 1) →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i) (k : ℕ) :
    (WeilConjectures.TraceFormula.Glue.matZ C).X (Int.ofNat (k + 1)) ⟶ (WeilConjectures.TraceFormula.Glue.liftAb K hK).X (Int.ofNat k) :=
  letI := AddCommGroup.zmodModule (hK (Int.ofNat k))
  ModuleCat.ofHom (Y := K.X (Int.ofNat k))
    ((s k).comp (ULift.moduleEquiv : ULift.{1} (Fin (r (k + 1)) → ZMod n) ≃ₗ[ZMod n] _).toLinearMap)


def _root_.WeilConjectures.TraceFormula.Glue.htpHom (s : ∀ i, C.toCx.X (i + 1) →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i) :
    ∀ i j : ℤ, (WeilConjectures.TraceFormula.Glue.matZ C).X i ⟶ (WeilConjectures.TraceFormula.Glue.liftAb K hK).X j
  | .ofNat (k + 1), .ofNat k' => if h : k' = k then by subst h; exact WeilConjectures.TraceFormula.Glue.htpHomAux s k' else 0
  | _, _ => 0

lemma _root_.WeilConjectures.TraceFormula.Glue.htpHom_succ (s : ∀ i, C.toCx.X (i + 1) →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i) (k : ℕ) :
    WeilConjectures.TraceFormula.Glue.htpHom s (Int.ofNat (k + 1)) (Int.ofNat k) = WeilConjectures.TraceFormula.Glue.htpHomAux s k := by
  simp only [WeilConjectures.TraceFormula.Glue.htpHom]
  split
  · rfl
  · contradiction


def _root_.WeilConjectures.TraceFormula.Glue.homotopyOfHtp (u : ∀ i, C.toCx.X i →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i)
    (hu : WeilConjectures.TraceFormula.Model.Cx.IsChain C.toCx (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q) u) (Φ : K ⟶ K)
    (F : ∀ i, (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i)
    (hF : ∀ i x, F i x = Φ.f i x)
    {φ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (ZMod n)} (hφ : C.IsEndo φ)
    (s : ∀ i, C.toCx.X (i + 1) →ₗ[ZMod n] (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).X i)
    (hs : ∀ i x, ((F i).comp (u i)) x =
      ((u i).comp (WeilConjectures.TraceFormula.Model.lin (C := C) (D := C) φ i)) x + WeilConjectures.TraceFormula.Model.Cx.hc C.toCx _ s i x) :
    Homotopy (WeilConjectures.TraceFormula.Glue.matToLift u hu ≫ WeilConjectures.TraceFormula.Glue.liftAbMap Φ) (WeilConjectures.TraceFormula.Glue.matEndo hφ ≫ WeilConjectures.TraceFormula.Glue.matToLift u hu) where
  hom := WeilConjectures.TraceFormula.Glue.htpHom s
  zero i j hij := by
    match i, j with
    | .ofNat (k + 1), .ofNat k' =>
      have : k' ≠ k := fun h ↦ hij (by subst h; rfl)
      simp only [WeilConjectures.TraceFormula.Glue.htpHom, dif_neg this]
    | .ofNat 0, _ => rfl
    | .negSucc _, _ => rfl
    | .ofNat (_ + 1), .negSucc _ => rfl
  comm i := by
    cases i with
    | negSucc k => exact (WeilConjectures.TraceFormula.Glue.matZ_isZero_negSucc C k).eq_of_src _ _
    | ofNat k =>
      rw [dNext_eq (WeilConjectures.TraceFormula.Glue.htpHom s)
        (show (ComplexShape.up ℤ).Rel (Int.ofNat k) (Int.ofNat (k + 1)) from rfl),
        WeilConjectures.TraceFormula.Glue.matZ_d_ofNat', WeilConjectures.TraceFormula.Glue.htpHom_succ]
      cases k with
      | zero =>
        rw [prevD_eq (WeilConjectures.TraceFormula.Glue.htpHom s)
          (show (ComplexShape.up ℤ).Rel (Int.negSucc 0) (Int.ofNat 0) from rfl),
          show WeilConjectures.TraceFormula.Glue.htpHom s (Int.ofNat 0) (Int.negSucc 0) = 0 from rfl, zero_comp, add_zero]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have h := hs 0 x.down
        change F 0 (u 0 x.down) = u 0 (φ 0 *ᵥ x.down) + s 0 (C.d 0 *ᵥ x.down) at h
        rw [hF] at h
        change Φ.f 0 (u 0 x.down) = s 0 (C.d 0 *ᵥ x.down) + u 0 (φ 0 *ᵥ x.down)
        exact h.trans (add_comm _ _)
      | succ k =>
        rw [prevD_eq (WeilConjectures.TraceFormula.Glue.htpHom s)
          (show (ComplexShape.up ℤ).Rel (Int.ofNat k) (Int.ofNat (k + 1)) from rfl), WeilConjectures.TraceFormula.Glue.htpHom_succ]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have h := hs (k + 1) x.down
        change F (k + 1) (u (k + 1) x.down) = u (k + 1) (φ (k + 1) *ᵥ x.down) +
          ((WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).d k (s k x.down) + s (k + 1) (C.d (k + 1) *ᵥ x.down)) at h
        rw [hF] at h
        change Φ.f (k + 1 : ℕ) (u (k + 1) x.down) = u (k + 1) (φ (k + 1) *ᵥ x.down) +
          ((WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).d k (s k x.down) + s (k + 1) (C.d (k + 1) *ᵥ x.down)) at h
        change Φ.f (k + 1 : ℕ) (u (k + 1) x.down) = s (k + 1) (C.d (k + 1) *ᵥ x.down) +
          (WeilConjectures.TraceFormula.Lam.abCx K n fun q ↦ hK q).d k (s k x.down) + u (k + 1) (φ (k + 1) *ᵥ x.down)
        refine h.trans ?_
        abel

end Htp

section Trace

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

end Trace

end WeilConjectures.TraceFormula.Glue

end


