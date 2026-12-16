-- Prove2me | Definitions.hex_d9.hex_1f.Def_OAIQ844VE019
-- name    : OAIQ844VE019
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:51:03.650035+00:00
-- url     : https://prove2.me/theorems/d91f0393-9d8b-5e7e-b272-44304a544df3
-- title:
--   Definitions bundle OAIQ844VE019 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 882 declarations of OpenAI's Lean: 239 definitions, 28 inductive types or structures, 57 instances and 558 theorems. The definitions and types are `AlgebraicGeometry.Scheme.Hom.SmoothIdeal`, `AlgebraicGeometry.Scheme.Hom.activeComap`, `AlgebraicGeometry.Scheme.Hom.rdim`, `AlgebraicGeometry.Scheme.Hom.spOs`, `AlgebraicGeometry.Scheme.IdealSheafData.Blowup.overOpen`, `AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup.BC`, `AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup.chart`, `AlgebraicGeometry.Scheme.regAtSubring`, `AlgebraicGeometry.Sp.resEquiv`, `OAI.NumberTheory.Transcendence.AbSh.Scalar`, `OAI.NumberTheory.Transcendence.AbSh.Sec`, `OAI.NumberTheory.Transcendence.AbSh.compHom`, `OAI.NumberTheory.Transcendence.AbSh.scalarInt`, `OAI.NumberTheory.Transcendence.AbSh.toSh`, `OAI.NumberTheory.Transcendence.CDGA.cx`, `OAI.NumberTheory.Transcendence.Coeffs`, `OAI.NumberTheory.Transcendence.Coeffs.Arrow`, `OAI.NumberTheory.Transcendence.Coeffs.Arrow.base`, `OAI.NumberTheory.Transcendence.Coeffs.Arrow.comp`, `OAI.NumberTheory.Transcendence.Coeffs.Arrow.id`, `OAI.NumberTheory.Transcendence.Coeffs.Hom`, `OAI.NumberTheory.Transcendence.Coeffs.Hom.arrow`, `OAI.NumberTheory.Transcendence.Coeffs.Hom.comp`, `OAI.NumberTheory.Transcendence.Coeffs.Hom.id`, `OAI.NumberTheory.Transcendence.Coeffs.atPt`, `OAI.NumberTheory.Transcendence.Coeffs.map`, `OAI.NumberTheory.Transcendence.Cx.Acyclic`, `OAI.NumberTheory.Transcendence.Cx.BoundedBelow`, `OAI.NumberTheory.Transcendence.Cx.Hom.H`, `OAI.NumberTheory.Transcendence.Cx.Hom.HLinear`, `OAI.NumberTheory.Transcendence.Cx.Hom.HSemilinear`, `OAI.NumberTheory.Transcendence.Cx.Hom.Linear`, `OAI.NumberTheory.Transcendence.Cx.Hom.Qiso`, `OAI.NumberTheory.Transcendence.Cx.Hom.Semilinear`, `OAI.NumberTheory.Transcendence.Cx.Hom.fLinear`, `OAI.NumberTheory.Transcendence.Cx.Hom.fSemilinear`, `OAI.NumberTheory.Transcendence.Cx.Hom.shift`, `OAI.NumberTheory.Transcendence.Cx.Homotopy`, `OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq`, `OAI.NumberTheory.Transcendence.Cx.Homotopy.post` and 227 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_CDGA_Cx`, `Transcendence_Deep_CDGA_Eps`, `Transcendence_Deep_Lisse_Basic`, `Transcendence_Geo_Blowup_Atlas`, `Transcendence_Geo_Blowup_Basic`, `Transcendence_Geo_Blowup_Construction`, `Transcendence_Geo_Blowup_Smooth`, `Transcendence_Geo_Cx_Actions`, `Transcendence_Geo_Cx_Basic`, `Transcendence_Geo_Cx_Exact`, `Transcendence_Geo_Cx_Fiber`, `Transcendence_Geo_Cx_Ops`, `Transcendence_Geo_Cx_Pairing`, `Transcendence_Geo_Cx_SemiBase`, `Transcendence_Geo_Cx_Shift`, `Transcendence_Geo_Cx_Tower`, `Transcendence_Geo_Deligne_Excise`, `Transcendence_Geo_Ideal_Basic`, `Transcendence_Geo_Ideal_Decompose`, `Transcendence_Geo_Ideal_Dense`, `Transcendence_Geo_Ideal_FG`, `Transcendence_Geo_Ideal_Map`, `Transcendence_Geo_Ideal_Point`, `Transcendence_Geo_Ideal_Smooth`, `Transcendence_Geo_Ideal_Sp`, `Transcendence_Geo_Log_Forms`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_IsPush`, `Transcendence_Geo_ModSh_Push`, `Transcendence_Geo_ModSh_Restrict`, `Transcendence_Geo_Point_ExtGeom`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_Residue`, `Transcendence_Geo_Proj_Line`, `Transcendence_Geo_Proj_VeryAmple`, `Transcendence_Geo_Scheme_Sheaf`, `Transcendence_Geo_Scheme_Stalk`, `Transcendence_Geo_Smooth_Affine`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Closed`, `Transcendence_Geo_Smooth_Defs`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_RingBasic`, `Transcendence_Geo_Smooth_RingCriterion`, `Transcendence_Geo_Smooth_RingTangent`, `Transcendence_Geo_Smooth_SNCBasic`, `Transcendence_Geo_Topos_Assoc`, `Transcendence_Geo_Topos_AssocCx`, `Transcendence_Geo_Topos_Basic`, `Transcendence_Geo_Topos_CxSh`, `Transcendence_Geo_Topos_Defs`, `Transcendence_Geo_Topos_Diagram`, `Transcendence_Geo_Topos_Geom`, `Transcendence_Geo_Topos_Linear`, `Transcendence_Geo_Topos_Push`, `Transcendence_Geo_Topos_PushCx`, `Transcendence_ToposInterop_Sheaves`, `Vojta_Geometry_Scheme_FunctionField`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE000` and `OAIQ844VE001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE043`, `OAIQ844VE044`, `OAIQ844VE054`, `OAIQ844VE055` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_76.hex_27.Def_OAIQ844VE000
import Definitions.hex_08.hex_53.Def_OAIQ844VE001

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concrete cochain complexes

This is a lightweight interface to ℤ-graded cochain complexes of abelian groups.
See the Mathlib bridge for compatibility with `CochainComplex` in Mathlib.
We represent them concretely to permit
* mixed-universe maps (e.g., between Godement resolutions resized to
  different universes),
* explicit cycle manipulations with low defeq overhead through many
  iterated complexes, cones, pushforwards and changes of scalars.

`d` is indexed by *both* degrees, and an equality rather than a support
condition; this convention is used throughout `OAI.NumberTheory.Transcendence.Cx`.

`X ⟶ₖ Y` is a cochain map; `X ⟶ Y` is available too (definitionally
the same) if universes align. Compositions are `g.comp f` (`f ≫ g`
also for aligned universes). `ext` for maps gives element-wise goals.

`X.Cycle`, `X.Bdry` are cocycle and coboundary predicates.
`X.H i` is the cohomology group (opaque API). Use `X.cl x` for the
class of a cocycle `x` (function totalized to permit rewriting).
For a cochain map `f` use `f.H i` for the induced map on cohomology;
`f.Qiso` says it's a quasi-isomorphism.
Given `a : X.H i` use `obtain ⟨x, hx, rfl⟩ := X.cl_surj a`.
`apply Cx.H_ext; intro x hx; simp [hx]` tests equality of two maps
from cohomology on such classes and simplifies (provide known
cocycles `hx` as simp arguments).
-/

section

open CategoryTheory

universe u v w u'

namespace OAI.NumberTheory.Transcendence

end OAI.NumberTheory.Transcendence

end

section
noncomputable section

open CategoryTheory
universe u v w u'

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {W : Cx.{u'}}
  {i j k : ℤ}

/-!
Implementation trick: keep H mostly opaque, for efficiency across many
layers of nested objects, but ensure `n •` with n : ℤ is definitionally
action by `n • id` (to avoid Module ℤ diamonds later).
The HCore names are internal.
-/

lemma cl_def {x : X.E i} (hx : X.Cycle x) : X.cl x = X.cyclesCl i ⟨x, hx⟩ := by
  unfold cl; rw [dite_eq_left hx]

@[simp] lemma cyclesCl_apply (x : X.cycles i) : X.cyclesCl i x = X.cl x.1 := by
  rw [cl_def x.2]

lemma cl_surj (a : X.H i) : ∃ x, X.Cycle x ∧ X.cl x = a := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ a
  exact ⟨x.1, x.2, (cl_def x.2).trans hx⟩

lemma cl_eq_zero {x : X.E i} (hx : X.Cycle x) : X.cl x = 0 ↔ X.Bdry x := by
  rw [cl_def hx]
  exact QuotientAddGroup.eq_zero_iff _

@[simp] lemma cl_zero : X.cl (0 : X.E i) = 0 :=
  (cl_eq_zero cycle_zero).mpr bdry_zero

@[simp] lemma cl_d (h : i + 1 = j) (x : X.E i) :
    X.cl (X.d h x) = 0 := (cl_eq_zero (cycle_d _ _)).mpr (bdry_d _ _)

section
variable {x y : X.E i}

@[simp] lemma cl_add (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x + y) = X.cl x + X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.add hy)]
  exact map_add (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cl_sub (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl (x - y) = X.cl x - X.cl y := by
  rw [cl_def hx, cl_def hy, cl_def (hx.sub hy)]
  exact map_sub (X.cyclesCl i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] lemma cl_neg (hx : X.Cycle x) : X.cl (-x) = -X.cl x := by
  rw [cl_def hx, cl_def hx.neg]
  exact map_neg (X.cyclesCl i) ⟨x, hx⟩

@[simp] lemma cl_zsmul (n : ℤ) (hx : X.Cycle x) : X.cl (n • x) = n • X.cl x := by
  rw [cl_def hx, cl_def (hx.zsmul n)]
  exact map_zsmul (X.cyclesCl i) n ⟨x, hx⟩

lemma cl_eq_cl (hx : X.Cycle x) (hy : X.Cycle y) :
    X.cl x = X.cl y ↔ X.Bdry (x - y) := by
  rw [← sub_eq_zero, ← cl_sub hx hy, cl_eq_zero (hx.sub hy)]

end

section
variable {A : Type*} [AddCommGroup A]

/-- Constructing maps out of cohomology. -/
def desc (X : Cx) (f : X.E i → A)
    (add : ∀ x y, X.Cycle x → X.Cycle y → f (x + y) = f x + f y)
    (bd : ∀ x, X.Bdry x → f x = 0) :
    X.H i →+ A :=
  QuotientAddGroup.lift _
    { toFun := fun x => f x.val
      map_zero' := bd _ bdry_zero
      map_add' := fun x y => add _ _ x.prop y.prop }
    (fun _ hx => bd _ hx)

@[simp] lemma desc_cl (f : X.E i → A) (add bd) {x : X.E i} (hx : X.Cycle x) :
    X.desc f add bd (X.cl x) = f x := by
  rw [cl_def hx]; rfl

lemma H_ext {f g : X.H i →+ A} (h : ∀ x, X.Cycle x → f (X.cl x) = g (X.cl x)) :
    f = g := by
  ext a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact h x hx

end

namespace Hom

/-- Map induced in cohomology. -/
@[expose, implicit_reducible] def H (f : X ⟶ₖ Y) (i : ℤ) : X.H i →+ Y.H i :=
  HCore.map f i

@[simp] lemma H_cl (f : X ⟶ₖ Y) {x : X.E i} (hx : X.Cycle x) :
    f.H i (X.cl x) = Y.cl (f.f i x) := by
  rw [cl_def hx, cl_def (hx.map f)]
  rfl

@[simp] lemma id_H (i : ℤ) : (id X).H i = AddMonoidHom.id _ := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma comp_H (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ₖ Y).H i = 0 := by
  apply H_ext; intro x hx; simp [hx]

@[simp] lemma add_H (f g : X ⟶ₖ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := by
  apply H_ext; intro x hx; simp [hx]

end Hom

section
variable {Y Z : Cx.{u}}

@[simp] lemma id_H (i : ℤ) : Hom.H (𝟙 X) i = AddMonoidHom.id _ := Hom.id_H i
@[simp] lemma comp_H (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    (f ≫ g).H i = (g.H i).comp (f.H i) := Hom.comp_H g f i
@[simp] lemma zero_H (i : ℤ) : (0 : X ⟶ Y).H i = 0 := Hom.zero_H i
@[simp] lemma add_H (f g : X ⟶ Y) (i : ℤ) : (f + g).H i = f.H i + g.H i := Hom.add_H f g i

end

/-- Vanishing in low chain degrees. -/
@[expose] def IsGE (X : Cx) (b : ℤ) : Prop := ∀ i, i < b → Subsingleton (X.E i)

/-- Vanishing in high chain degrees. -/
@[expose] def IsLE (X : Cx) (b : ℤ) : Prop := ∀ i, b < i → Subsingleton (X.E i)

@[expose] def BoundedBelow (X : Cx) : Prop := ∃ b, X.IsGE b

@[expose] def Acyclic (X : Cx) : Prop := ∀ i, Subsingleton (X.H i)

namespace Hom

/-- A quasi-isomorphism. -/
@[expose] def Qiso (f : X ⟶ₖ Y) : Prop := ∀ i, Function.Bijective (f.H i)

@[simp] lemma qiso_id : (id X).Qiso := by
  intro i; rw [id_H]; exact Function.bijective_id

end Hom
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Actions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

/-- Action of R on a complex. Equivalently an R-module complex. -/
class Scalar (X : Cx) (R : Type*) [Ring R] where
  [inst (i : ℤ) : Module R (X.E i)]
  d_smul {i j : ℤ} (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x

attribute [implicit_reducible] Scalar.inst
attribute [instance low] Scalar.inst

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

section
variable [X.Scalar R]

@[simp] lemma d_smul (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x :=
  Scalar.d_smul ..

/-- Multiplication by a scalar. -/
@[implicit_reducible] def smulMap (X : Cx) [X.Scalar R] (r : R) : X ⟶ₖ X where
  f _ := {
    toFun := fun x => r • x
    map_zero' := smul_zero _
    map_add' := smul_add _ }
  comm _ _ := d_smul ..

@[simp] lemma smulMap_f_apply (r : R) (x : X.E i) : (X.smulMap r).f i x = r • x := rfl

instance (priority := low) moduleH : Module R (X.H i) where
  smul r := (X.smulMap r).H i
  smul_add r := map_add _
  smul_zero r := map_zero _
  one_smul x := by
    change (X.smulMap (1 : R)).H i x = x
    rw [show X.smulMap (1 : R) = Hom.id X by ext; simp]
    simp
  mul_smul r s x := by
    have h : X.smulMap (r * s) = (X.smulMap r).comp (X.smulMap s) := by
      ext; simp [mul_smul]
    change (X.smulMap (r * s)).H i x = _
    rw [h, Hom.comp_H]
    rfl
  add_smul r s x := by
    have h : X.smulMap (r + s) = X.smulMap r + X.smulMap s := by
      ext; simp [add_smul]
    change (X.smulMap (r + s)).H i x = _
    rw [h, Hom.add_H]
    rfl
  zero_smul x := by
    change (X.smulMap (0 : R)).H i x = _
    rw [show X.smulMap (0 : R) = 0 by ext; simp, Hom.zero_H]
    rfl

end

@[implicit_reducible]
def scalarInt (X : Cx) : X.Scalar ℤ where
  d_smul _ _ _ := map_zsmul ..

section
variable [X.Scalar R]

@[simp] lemma smulMap_H_apply (r : R) (x : X.H i) : (X.smulMap r).H i x = r • x := rfl

@[simp] lemma Cycle.smul (r : R) {x : X.E i} (hx : X.Cycle x) : X.Cycle (r • x) :=
  hx.map (X.smulMap r)

@[simp] lemma cl_smul (r : R) {x : X.E i} (hx : X.Cycle x) : X.cl (r • x) = r • X.cl x :=
  ((X.smulMap r).H_cl hx).symm

instance moduleHComm [X.Scalar S] [SMulCommClass R S (X.E i)] :
    SMulCommClass R S (X.H i) where
  smul_comm r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_comm r s x]

end

def dLinear (X : Cx) (R : Type*) [Ring R] [X.Scalar R] (h : i + 1 = j) :
    X.E i →ₗ[R] X.E j where
  __ := X.d h
  map_smul' := d_smul h

@[simp] lemma dLinear_apply [X.Scalar R] (h : i + 1 = j) (x : X.E i) :
    X.dLinear R h x = X.d h x := rfl

/-- Restriction along a ring map. -/
@[implicit_reducible]
def compHom (X : Cx) [X.Scalar S] (f : R →+* S) : X.Scalar R where
  inst _ := Module.compHom _ f
  d_smul _ r _ := d_smul _ (f r) _

/-- The endomorphism action. -/
@[implicit_reducible]
def scalarEnd (X : Cx) : X.Scalar (End X) where
  inst i := {
    smul := fun f x => f.f i x
    smul_add _ := map_add _
    smul_zero _ := map_zero _
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
    add_smul _ _ _ := rfl
    zero_smul _ := rfl }
  d_smul _ f _ := f.comm ..

/-- Action from a ring hom into cochain endomorphisms. -/
@[implicit_reducible]
def Scalar.ofEnd (f : R →+* End X) : X.Scalar R :=
  letI := X.scalarEnd
  X.compHom f

def smulEnd (X : Cx) (R : Type*) [Ring R] [X.Scalar R] : R →+* End X where
  toFun := X.smulMap
  map_zero' := Hom.ext (fun _ _ => zero_smul _ _)
  map_add' _ _ := Hom.ext (fun _ _ => add_smul _ _ _)
  map_one' := Hom.ext (fun _ _ => one_smul _ _)
  map_mul' _ _ := Hom.ext (fun _ _ => mul_smul _ _ _)

@[simp] lemma smulEnd_apply [X.Scalar R] (r : R) :
    (X.smulEnd R r : X ⟶ₖ X) = X.smulMap r := rfl

namespace Hom

/-- A cochain map linear along a ring hom. -/
def Semilinear (f : X ⟶ₖ Y) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop :=
  ∀ (i : ℤ) (r : R) (x : X.E i), f.f i (r • x) = σ r • f.f i x

def Linear (f : X ⟶ₖ Y) (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R] : Prop :=
  ∀ (i : ℤ) (r : R) (x : X.E i), f.f i (r • x) = r • f.f i x

variable {f : X ⟶ₖ Y}

section
variable [X.Scalar R] [Y.Scalar S] {σ : R →+* S}

def fSemilinear (f : X ⟶ₖ Y) (h : f.Semilinear σ) (i : ℤ) :
    X.E i →ₛₗ[σ] Y.E i where
  __ := f.f i
  map_smul' := h i

@[simp] lemma fSemilinear_apply (h : f.Semilinear σ) (x : X.E i) :
    f.fSemilinear h i x = f.f i x := rfl

lemma Semilinear.H_smul (h : f.Semilinear σ) (r : R) (a : X.H i) :
    f.H i (r • a) = σ r • f.H i a := by
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  rw [← cl_smul _ hx, H_cl _ (hx.smul _), h, cl_smul _ (hx.map _), H_cl _ hx]

def HSemilinear (f : X ⟶ₖ Y) (h : f.Semilinear σ) (i : ℤ) :
    X.H i →ₛₗ[σ] Y.H i where
  __ := f.H i
  map_smul' := h.H_smul

@[simp] lemma HSemilinear_apply (h : f.Semilinear σ) (x : X.H i) :
    f.HSemilinear h i x = f.H i x := rfl

@[simp] lemma semilinear_zero : (0 : X ⟶ₖ Y).Semilinear σ := by intro i r x; simp

end

section
variable [X.Scalar R] [Y.Scalar R]

lemma Linear.semi (h : f.Linear R) : f.Semilinear (RingHom.id R) := h

def fLinear (f : X ⟶ₖ Y) (h : f.Linear R) (i : ℤ) : X.E i →ₗ[R] Y.E i :=
  f.fSemilinear h.semi i

@[simp] lemma fLinear_apply (h : f.Linear R) (x : X.E i) : f.fLinear h i x = f.f i x := rfl

def HLinear (f : X ⟶ₖ Y) (h : f.Linear R) (i : ℤ) : X.H i →ₗ[R] Y.H i :=
  f.HSemilinear h.semi i

@[simp] lemma HLinear_apply (h : f.Linear R) (x : X.H i) : f.HLinear h i x = f.H i x := rfl

@[simp] lemma linear_id : (id X).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_zero : (0 : X ⟶ₖ Y).Linear R := semilinear_zero (σ := RingHom.id R)

end

end Hom

variable {C D : Type*} [Category* C] [Category* D]

/-- An R-action on a diagram. -/
class ScalarF (R : Type*) [Ring R] (P : C ⥤ Cx) where
  [scalar (i : C) : (P.obj i).Scalar R]
  linear {i j : C} (f : i ⟶ j) : (P.map f).Linear R

attribute [implicit_reducible] ScalarF.scalar
attribute [instance low] ScalarF.scalar

@[implicit_reducible]
def ScalarF.comp (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := inferInstanceAs ((P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

@[simp] lemma linear_map (P : C ⥤ Cx) [ScalarF R P] {i j : C} (f : i ⟶ j) :
    (P.map f).Linear R := ScalarF.linear f

/-- A natural transformation between diagrams, possibly in different universes. -/
structure NatX (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) where
  app (i : C) : P.obj i ⟶ₖ Q.obj i
  naturality {i j : C} (f : i ⟶ j) :
    (Q.map f).comp (app i) = (app j).comp (P.map f)

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}

namespace NatX

lemma naturality_apply (α : NatX P Q) {a b : C} (f : a ⟶ b) (x : (P.obj a).E i) :
    (Q.map f).f i ((α.app a).f i x) = (α.app b).f i ((P.map f).f i x) :=
  congrArg (fun g => g.f i x) (α.naturality f)

def id (P : C ⥤ Cx) : NatX P P where
  app _ := Hom.id _
  naturality _ := rfl

def comp (β : NatX Q V) (α : NatX P Q) : NatX P V where
  app i := (β.app i).comp (α.app i)
  naturality f := by rw [← Hom.comp_assoc, β.naturality, Hom.comp_assoc, α.naturality, ← Hom.comp_assoc]

@[simp] lemma id_app (i : C) : (id P).app i = Hom.id _ := rfl
@[simp] lemma comp_app (β : NatX Q V) (α : NatX P Q) (i : C) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : NatX P Q) : (id Q).comp α = α := rfl
@[simp] lemma comp_id (α : NatX P Q) : α.comp (id P) = α := rfl

instance instZero : Zero (NatX P Q) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (NatX P Q) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instNeg : Neg (NatX P Q) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instSub : Sub (NatX P Q) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instSMulNat : SMul ℕ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance instSMulInt : SMul ℤ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp [naturality_apply]⟩⟩

@[simp] lemma zero_app (i : C) : (0 : NatX P Q).app i = 0 := rfl
@[simp] lemma add_app (α β : NatX P Q) (i : C) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : NatX P Q) (i : C) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : NatX P Q) (i : C) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl

def whisker (α : NatX P Q) (F : D ⥤ C) : NatX (F ⋙ P) (F ⋙ Q) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

@[simp] lemma whisker_app (α : NatX P Q) (F : D ⥤ C) (i : D) :
    (α.whisker F).app i = α.app (F.obj i) := rfl

section
variable {Q : C ⥤ Cx.{u}}

def toNatTrans (α : NatX P Q) : P ⟶ Q where
  app := α.app
  naturality _ _ f := (α.naturality f).symm

def ofNatTrans (α : P ⟶ Q) : NatX P Q where
  app := α.app
  naturality f := (α.naturality f).symm

@[simp] lemma toNatTrans_app (α : NatX P Q) (i : C) :
    α.toNatTrans.app i = α.app i := rfl
@[simp] lemma ofNatTrans_app (α : P ⟶ Q) (i : C) : (ofNatTrans α).app i = α.app i := rfl
@[simp] lemma of_toNatTrans (α : NatX P Q) : ofNatTrans α.toNatTrans = α := rfl
@[simp] lemma to_ofNatTrans (α : P ⟶ Q) : (ofNatTrans α).toNatTrans = α := rfl

end

end NatX

attribute [local instance] scalarInt

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Pairing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pairings of complexes

`Pairing X Y Z` consists of bi-additive operations indexed by three
degrees, with Leibniz rule. Use `p.f h x y`, `p.leibniz h hi hj hk x y`
where h : i+j=k and hi : i+1 = i', etc.
The induced pairing `p.H h` on cohomology satisfies `p.H_cl`.
Naturality `p.Maps q a b c` and associativity `p.Assoc q r s`
descend to cohomology (`.H` methods).
`p.flip` is the Koszul transpose; graded commutativity means
`p.flip = p`. Also: pre/post-composition, bilinearity over scalars,
DGA laws, pairings of diagrams (`PairingF`).

`Cx.biAdd` makes a bi-additive map `A →+ B →+ C` from bi-additivity.
`Cx.sign : ℤ → ℤ` is (-1)^i; use `sign i • ...`.
-/

section
noncomputable section

open CategoryTheory
universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

/-- (-1)^i. -/
def sign (i : ℤ) : ℤ := i.negOnePow

variable {i j k : ℤ}

@[simp] lemma sign_zero : sign 0 = 1 := rfl
@[simp] lemma sign_one : sign 1 = -1 := rfl
lemma sign_add (i j : ℤ) : sign (i+j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_add i j)
lemma sign_sub (i j : ℤ) : sign (i-j) = sign i * sign j :=
  congrArg Units.val (Int.negOnePow_sub i j)
@[simp] lemma sign_neg (i : ℤ) : sign (-i) = sign i :=
  congrArg Units.val (Int.negOnePow_neg i)
@[simp] lemma sign_add_one (i : ℤ) : sign (i+1) = -sign i :=
  congrArg Units.val (Int.negOnePow_succ i)
@[simp] lemma sign_sub_one (i : ℤ) : sign (i-1) = -sign i := by simp [sign_sub]
@[simp] lemma sign_mul_self (i : ℤ) : sign i * sign i = 1 := by
  rw [← sign_sub, sub_self, sign_zero]

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

@[simp] lemma sign_smul_sign_smul (i : ℤ) (x : A) : sign i • sign i • x = x := by
  rw [← mul_smul, sign_mul_self, one_smul]

@[simp] lemma sign_smul_eq_zero (i : ℤ) (x : A) : sign i • x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← sign_smul_sign_smul i x, h, smul_zero], by rintro rfl; simp⟩

/-- Constructor from bi-additivity. -/
@[implicit_reducible] def biAdd (f : A → B → C)
    (left : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (right : ∀ x y y', f x (y + y') = f x y + f x y') :
    A →+ B →+ C where
  toFun x := {
    toFun := f x
    map_add' := right x
    map_zero' := by simpa using (right x 0 0).symm }
  map_add' x x' := AddMonoidHom.ext (left x x')
  map_zero' := AddMonoidHom.ext fun y => show f 0 y = 0 by
    simpa using (left 0 0 y).symm

@[simp] lemma biAdd_apply (f : A → B → C) (left right) (x y) :
    biAdd f left right x y = f x y := rfl

end

/-- Bi-additive cup operation, with Koszul sign Leibniz rule. -/
structure Pairing (X : Cx.{u}) (Y : Cx.{v}) (Z : Cx.{w}) where
  f {i j k : ℤ} (h : i + j = k) : X.E i →+ Y.E j →+ Z.E k
  leibniz {i j k i' j' k' : ℤ} (h : i + j = k) (hi : i+1 = i') (hj : j+1 = j') (hk : k+1 = k')
    (x : X.E i) (y : Y.E j) :
    Z.d hk (f h x y) =
      f (by omega) (X.d hi x) y + sign i • f (by omega) x (Y.d hj y)

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}

namespace Pairing

@[ext] lemma ext {p q : Pairing X Y Z}
    (h : ∀ i j k (e : i + j = k) x y, p.f e x y = q.f e x y) : p = q := by
  cases p; cases q; congr
  funext i j k e
  exact AddMonoidHom.ext fun x => AddMonoidHom.ext (h _ _ _ e x)

section
variable (p : Pairing X Y Z) (h : i + j = k)

@[simp] lemma cycle {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    Z.Cycle (p.f h x y) := by
  unfold Cycle; rw [p.leibniz h rfl rfl, hx.d_zero, hy.d_zero]; simp

lemma bdry_left {x : X.E i} {y : Y.E j} (hx : X.Bdry x) (hy : Y.Cycle y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨x, rfl⟩ := hx
  refine ⟨p.f (by omega) x y, ?_⟩
  rw [p.leibniz _ (sub_add_cancel _ _) rfl, hy.d_zero]
  simp

lemma bdry_right {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Bdry y) :
    Z.Bdry (p.f h x y) := by
  obtain ⟨y, rfl⟩ := hy
  refine ⟨sign i • p.f (by omega) x y, ?_⟩
  rw [map_zsmul, p.leibniz _ rfl (sub_add_cancel _ _), hx.d_zero]
  simp

-- First descend on the right, for left cycles.
open Classical in
def rightH (p : Pairing X Y Z) (h : i + j = k) (x : X.E i) : Y.H j →+ Z.H k :=
  if hx : X.Cycle x then
    Y.desc (fun y => Z.cl (p.f h x y))
      (by intro y y' hy hy'; simp [hx, hy, hy'])
      (by
        intro y hy
        have b := p.bdry_right h hx hy
        exact (cl_eq_zero b.cycle).mpr b)
  else 0

lemma rightH_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.rightH h x (Y.cl y) = Z.cl (p.f h x y) := by
  rw [rightH, dite_eq_left hx, desc_cl _ _ _ hy]

/-- Induced pairing in cohomology. -/
def H (p : Pairing X Y Z) (h : i + j = k) : X.H i →+ Y.H j →+ Z.H k :=
  X.desc (p.rightH h)
    (by
      intro x x' hx hx'
      apply H_ext
      intro y hy
      simp [rightH_cl, hx, hx', hy])
    (by
      intro x hx
      apply H_ext
      intro y hy
      have b := p.bdry_left h hx hy
      rw [rightH_cl _ _ hx.cycle hy]
      exact (cl_eq_zero b.cycle).mpr b)

@[simp] lemma H_cl {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    p.H h (X.cl x) (Y.cl y) = Z.cl (p.f h x y) := by
  rw [H, desc_cl _ _ _ hx, rightH_cl _ _ hx hy]

/-- Koszul transpose. -/
def flip (p : Pairing X Y Z) : Pairing Y X Z where
  f {i j _} h := sign (i*j) • (p.f ((add_comm j i).trans h)).flip
  leibniz {i j k i' j' _} h hi hj hk y x := by
    subst i'; subst j'
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.flip_apply, map_zsmul]
    rw [p.leibniz _ rfl rfl, add_mul, one_mul, mul_add, mul_one,
      sign_add, sign_add, smul_add, add_comm]
    simp only [mul_smul]
    rw [smul_comm (sign i), sign_smul_sign_smul]

@[simp] lemma flip_f_apply (y : Y.E i) (x : X.E j) :
    p.flip.f h y x = sign (i*j) • p.f (by omega) x y := rfl

@[simp] lemma flip_flip : p.flip.flip = p := by
  ext i j k h x y
  simp [mul_comm i j]

@[simp] lemma flip_H_apply (y : Y.H i) (x : X.H j) :
    p.flip.H h y x = sign (i*j) • p.H (by omega) x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

/-- Naturality square. -/
def Maps (p : Pairing X Y Z) (q : Pairing X' Y' Z')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z') : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) x y,
    c.f k (p.f h x y) = q.f h (a.f i x) (b.f j y)

section
variable {p} {q : Pairing X' Y' Z'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

lemma Maps.flip (m : p.Maps q a b c) : p.flip.Maps q.flip b a c := by
  intro i j k h y x
  rw [flip_f_apply, flip_f_apply, map_zsmul, m]

end

def pre (p : Pairing X Y Z) (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) : Pairing X' Y' Z where
  f h := biAdd (fun x y => p.f h (a.f _ x) (b.f _ y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [p.leibniz h hi hj, a.comm, b.comm]

@[simp] lemma pre_f_apply (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) (x : X'.E i) (y : Y'.E j) :
    (p.pre a b).f h x y = p.f h (a.f i x) (b.f j y) := rfl

def post (p : Pairing X Y Z) (c : Z ⟶ₖ Z') : Pairing X Y Z' where
  f h := biAdd (fun x y => c.f _ (p.f h x y)) (by simp) (by simp)
  leibniz h hi hj hk x y := by
    simp only [biAdd_apply]
    rw [c.comm, p.leibniz h hi hj, map_add, map_zsmul]

@[simp] lemma post_f_apply (c : Z ⟶ₖ Z') (x : X.E i) (y : Y.E j) :
    (p.post c).f h x y = c.f k (p.f h x y) := rfl

@[simp] lemma pre_H_apply (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) (x : X'.H i) (y : Y'.H j) :
    (p.pre a b).H h x y = p.H h (a.H i x) (b.H j y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

@[simp] lemma post_H_apply (c : Z ⟶ₖ Z') (x : X.H i) (y : Y.H j) :
    (p.post c).H h x y = c.H k (p.H h x y) := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  simp [hx, hy]

end

def LeftLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [X.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h (r • x) y = r • p.f h x y

def RightLinear (p : Pairing X Y Z) (R : Type*) [Ring R] [Y.Scalar R] [Z.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) x y, p.f h x (r • y) = r • p.f h x y

structure Bilinear (p : Pairing X Y Z) (R : Type*)
    [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R] : Prop where
  left : p.LeftLinear R
  right : p.RightLinear R

section
variable {R : Type*} [Ring R] [Z.Scalar R] {p : Pairing X Y Z}

lemma LeftLinear.H [X.Scalar R] (hp : p.LeftLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h (r • x) y = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hx, H_cl _ _ (hx.smul r) hy, H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

lemma RightLinear.H [Y.Scalar R] (hp : p.RightLinear R) (h : i+j=k) (r : R)
    (x : X.H i) (y : Y.H j) :
    p.H h x (r • y) = r • p.H h x y := by
  obtain ⟨x, hx, rfl⟩ := cl_surj x
  obtain ⟨y, hy, rfl⟩ := cl_surj y
  rw [← cl_smul _ hy, H_cl _ _ hx (hy.smul r), H_cl _ _ hx hy, hp, cl_smul _ (p.cycle h hx hy)]

end

section
variable {R : Type*} [CommRing R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

def fLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.E i →ₗ[R] Y.E j →ₗ[R] Z.E k :=
  LinearMap.mk₂ R (fun x y => p.f h x y) (by simp) (hp.left h) (by simp) (hp.right h)

def HLinear (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k) :
    X.H i →ₗ[R] Y.H j →ₗ[R] Z.H k :=
  LinearMap.mk₂ R (fun x y => p.H h x y) (by simp) (hp.left.H h) (by simp) (hp.right.H h)

@[simp] lemma fLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.E i) (y : Y.E j) : p.fLinear hp h x y = p.f h x y := rfl

@[simp] lemma HLinear_apply (p : Pairing X Y Z) (hp : p.Bilinear R) (h : i+j=k)
    (x : X.H i) (y : Y.H j) : p.HLinear hp h x y = p.H h x y := rfl

end

end Pairing

variable {C D : Type*} [Category* C] [Category* D]

/-- Natural pairing of diagrams. -/
@[ext] structure PairingF (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) (V : C ⥤ Cx.{w}) where
  app (i : C) : Pairing (P.obj i) (Q.obj i) (V.obj i)
  naturality {i j : C} (f : i ⟶ j) :
    (app i).Maps (app j) (P.map f) (Q.map f) (V.map f)

namespace PairingF

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}
  {P' : C ⥤ Cx.{u'}} {Q' : C ⥤ Cx.{v'}} {V' : C ⥤ Cx.{w'}}

def flip (p : PairingF P Q V) : PairingF Q P V where
  app i := (p.app i).flip
  naturality f := (p.naturality f).flip

@[simp] lemma flip_app (p : PairingF P Q V) (i : C) : p.flip.app i = (p.app i).flip := rfl
@[simp] lemma flip_flip (p : PairingF P Q V) : p.flip.flip = p := by ext; simp

def pre (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) : PairingF P' Q' V where
  app i := (p.app i).pre (a.app i) (b.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, p.naturality,
      a.naturality_apply, b.naturality_apply]

@[simp] lemma pre_app (p : PairingF P Q V) (a : NatX P' P) (b : NatX Q' Q) (i : C) :
    (p.pre a b).app i = (p.app i).pre (a.app i) (b.app i) := rfl

def post (p : PairingF P Q V) (c : NatX V V') : PairingF P Q V' where
  app i := (p.app i).post (c.app i)
  naturality f := by
    intro i j k h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, c.naturality_apply, p.naturality]

@[simp] lemma post_app (p : PairingF P Q V) (c : NatX V V') (i : C) :
    (p.post c).app i = (p.app i).post (c.app i) := rfl

def whisker (p : PairingF P Q V) (F : D ⥤ C) : PairingF (F ⋙ P) (F ⋙ Q) (F ⋙ V) where
  app i := p.app (F.obj i)
  naturality f := p.naturality (F.map f)

@[simp] lemma whisker_app (p : PairingF P Q V) (F : D ⥤ C) (i : D) :
    (p.whisker F).app i = p.app (F.obj i) := rfl

end PairingF
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Ops
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic constructions: products, single

* `X.prod Y`: use `prod.fst`, `prod.snd`, `prod.mk`, not `.1` or raw
  pairs. Thus `ext` + `simp` works on the projections.
  `prod.π₁` and `prod.π₂` are the corresponding cochain maps.
* `pi X`: likewise `pi.eval`, `pi.mk`.
* `single n A`: `A` concentrated in degree `n`. Use `single.val`
  (coordinate, defined any degree), `single.mk n` (in degree n).
  `single.lift` for mapping into, `single.desc` for mapping out.

Cohomology computed by `HEquiv` in each namespace (`prod`, `pi`,
`single`).
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R S : Type*} [Ring R] [Ring S] {i j k : ℤ}

/-! ## Binary product -/

@[implicit_reducible] def prod (X : Cx) (Y : Cx) : Cx where
  E i := .of (X.E i × Y.E i)
  d h := (X.d h).prodMap (Y.d h)
  d_d _ _ x := Prod.ext (X.d_d _ _ x.1) (Y.d_d _ _ x.2)

instance instScalarProd [X.Scalar R] [Y.Scalar R] : (X.prod Y).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E i))
  d_smul _ _ _ := Prod.ext (d_smul ..) (d_smul ..)

namespace prod

def mk (x : X.E i) (y : Y.E i) : (X.prod Y).E i := (x,y)

def fst : (X.prod Y).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (X.prod Y).E i →+ Y.E i := AddMonoidHom.snd _ _

@[ext]
lemma ext {x y : (X.prod Y).E i} (h₁ : fst x = fst y) (h₂ : snd x = snd y) : x = y :=
  Prod.ext h₁ h₂

@[simp] lemma fst_mk (x : X.E i) (y : Y.E i) : fst (mk x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E i) : snd (mk x y) = y := rfl
@[simp] lemma mk_eta (x : (X.prod Y).E i) : mk (fst x) (snd x) = x := rfl

@[simp] lemma fst_d (h : i+1=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).d h x) = Y.d h (snd x) := rfl

@[simp] lemma fst_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul [X.Scalar R] [Y.Scalar R] (r : R) (x : (X.prod Y).E i) :
    snd (r • x) = r • snd x := rfl

def π₁ (X : Cx) (Y : Cx) : X.prod Y ⟶ₖ X where
  f _ := fst
  comm _ _ := rfl
def π₂ (X : Cx) (Y : Cx) : X.prod Y ⟶ₖ Y where
  f _ := snd
  comm _ _ := rfl

@[simp] lemma π₁_f : (π₁ X Y).f i = fst := rfl
@[simp] lemma π₂_f : (π₂ X Y).f i = snd := rfl

@[simp] lemma cycle_fst {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : X.Cycle (fst x) :=
  hx.map (π₁ X Y)
@[simp] lemma cycle_snd {x : (X.prod Y).E i} (hx : (X.prod Y).Cycle x) : Y.Cycle (snd x) :=
  hx.map (π₂ X Y)

def lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : Z ⟶ₖ X.prod Y where
  f i := (f.f i).prod (g.f i)
  comm h x := ext (f.comm h x) (g.comm h x)

@[simp] lemma lift_f_apply (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) (z : Z.E i) :
    (lift f g).f i z = mk (f.f i z) (g.f i z) := rfl
@[simp] lemma π₁_lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : (π₁ _ _).comp (lift f g) = f := rfl
@[simp] lemma π₂_lift (f : Z ⟶ₖ X) (g : Z ⟶ₖ Y) : (π₂ _ _).comp (lift f g) = g := rfl

def inl (X : Cx) (Y : Cx) : X ⟶ₖ X.prod Y := lift (Hom.id X) 0
def inr (X : Cx) (Y : Cx) : Y ⟶ₖ X.prod Y := lift 0 (Hom.id Y)

@[simp] lemma inl_f_apply (x : X.E i) : (inl X Y).f i x = mk x 0 := rfl
@[simp] lemma inr_f_apply (y : Y.E i) : (inr X Y).f i y = mk 0 y := rfl

def map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') :
    X.prod Y ⟶ₖ X'.prod Y' :=
  lift (f.comp (π₁ _ _)) (g.comp (π₂ _ _))

@[simp] lemma fst_map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') (z : (X.prod Y).E i) :
    fst ((map f g).f i z) = f.f i (fst z) := rfl
@[simp] lemma snd_map {X' : Cx} {Y' : Cx} (f : X ⟶ₖ X') (g : Y ⟶ₖ Y') (z : (X.prod Y).E i) :
    snd ((map f g).f i z) = g.f i (snd z) := rfl

section
variable [X.Scalar R] [Y.Scalar R]

@[simp] lemma linear_π₁ : (π₁ X Y).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π₂ : (π₂ X Y).Linear R := fun _ _ _ => rfl

end

end prod

/-! ## Products -/

variable {ι : Type*}

@[implicit_reducible] def pi (X : ι → Cx) : Cx where
  E i := .of (∀ a, (X a).E i)
  d h := AddMonoidHom.pi (fun a => ((X a).d h).comp (Pi.evalAddMonoidHom _ a))
  d_d _ _ _ := funext (fun _ => d_d ..)

namespace pi

variable {X : ι → Cx.{u}}

instance instScalar [∀ a, (X a).Scalar R] : (pi X).Scalar R where
  inst i := inferInstanceAs (Module R (∀ a, (X a).E i))
  d_smul _ _ _ := funext (fun _ => d_smul ..)

def mk (x : ∀ a, (X a).E i) : (pi X).E i := x

def eval (a : ι) : (pi X).E i →+ (X a).E i := Pi.evalAddMonoidHom _ a

@[ext] lemma ext {x y : (pi X).E i} (h : ∀ a, eval a x = eval a y) : x = y := funext h

@[simp] lemma eval_mk (x : ∀ a, (X a).E i) (a : ι) : eval a (mk x) = x a := rfl
@[simp] lemma mk_eta (x : (pi X).E i) : mk (fun a => eval a x) = x := rfl

@[simp] lemma eval_d (h : i+1=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).d h x) = (X a).d h (eval a x) := rfl
@[simp] lemma eval_smul [∀ a, (X a).Scalar R] (r : R) (x : (pi X).E i) (a : ι) :
    eval a (r • x) = r • eval a x := rfl

def π (X : ι → Cx) (a : ι) : pi X ⟶ₖ X a where
  f _ := eval a
  comm _ _ := rfl
@[simp] lemma π_f (a : ι) : (π X a).f i = eval a := rfl

def lift (f : ∀ a, Y ⟶ₖ X a) : Y ⟶ₖ pi X where
  f i := AddMonoidHom.pi (fun a => (f a).f i)
  comm h x := ext fun a => (f a).comm h x

@[simp] lemma eval_lift (f : ∀ a, Y ⟶ₖ X a) (x : Y.E i) (a : ι) :
    eval a ((lift f).f i x) = (f a).f i x := rfl
@[simp] lemma π_lift (f : ∀ a, Y ⟶ₖ X a) (a : ι) : (π X a).comp (lift f) = f a := rfl

def map {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) : pi X ⟶ₖ pi X' :=
  lift fun a => (f a).comp (π X a)

@[simp] lemma eval_map {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) (x : (pi X).E i) (a : ι) :
    eval a ((map f).f i x) = (f a).f i (eval a x) := rfl

section
variable [∀ a, (X a).Scalar R]

@[simp] lemma linear_π (a : ι) : (π X a).Linear R := fun _ _ _ => rfl

end

@[simp] lemma cycle_eval {x : (pi X).E i} (hx : (pi X).Cycle x) (a : ι) :
    (X a).Cycle (eval a x) :=
  hx.map (π X a)

lemma cycle_iff (x : (pi X).E i) :
    (pi X).Cycle x ↔ ∀ a, (X a).Cycle (eval a x) :=
  ⟨cycle_eval, fun h => ext h⟩

lemma bdry_iff (x : (pi X).E i) :
    (pi X).Bdry x ↔ ∀ a, (X a).Bdry (eval a x) := by
  refine ⟨fun h a => h.map (π X a), fun h => ?_⟩
  choose y hy using h
  exact ⟨mk y, ext hy⟩

def HEquiv (X : ι → Cx) (i : ℤ) : (pi X).H i ≃+ (∀ a, (X a).H i) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun a => (π X a).H i) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro m
      obtain ⟨x, hx, rfl⟩ := cl_surj m
      intro h
      rw [cl_eq_zero hx, bdry_iff]
      intro a
      rw [← cl_eq_zero (cycle_eval hx a)]
      exact ((π X a).H_cl hx).symm.trans (congrFun h a)
    · intro m
      choose x hx hx' using fun a => cl_surj (m a)
      have hc : (pi X).Cycle (mk x) := (cycle_iff _).mpr hx
      exact ⟨(pi X).cl (mk x), funext fun a => ((π X a).H_cl hc).trans (hx' a)⟩)

@[simp] lemma HEquiv_apply (m : (pi X).H i) (a : ι) :
    HEquiv X i m a = (π X a).H i m := rfl

@[simp] lemma π_lift_H (f : ∀ a, Y ⟶ₖ X a) (m : Y.H i) (a : ι) :
    (π X a).H i ((lift f).H i m) = (f a).H i m := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_lift]

@[simp] lemma π_map_H {X' : ι → Cx} (f : ∀ a, X a ⟶ₖ X' a) (m : (pi X).H i) (a : ι) :
    (π X' a).H i ((map f).H i m) = (f a).H i ((π X a).H i m) := by simp [map]

end pi

/-! ## Single -/

/-- Support subgroup (all if p, zero otherwise). -/
@[implicit_reducible] def supported (p : Prop) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ¬p → x = 0}
  zero_mem' := fun _ => rfl
  add_mem' hx hy hn := by rw [hx hn, hy hn, add_zero]
  neg_mem' hx hn := by rw [hx hn, neg_zero]

@[implicit_reducible] def supportedSubmodule (R : Type*) [Ring R]
    (p : Prop) (A : Type*) [AddCommGroup A] [Module R A] : Submodule R A where
  __ := supported p A
  smul_mem' _ _ hx hn := by rw [hx hn, smul_zero]

/-- A group in degree n. -/
@[implicit_reducible] def single (n : ℤ) (A : Type*) [AddCommGroup A] : Cx where
  E i := .of (supported (i = n) A)
  d _ := 0
  d_d _ _ _ := rfl

namespace single

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℤ}

instance instScalarOfModule [Module R A] : (single n A).Scalar R where
  inst i := inferInstanceAs (Module R (supportedSubmodule R (i=n) A))
  d_smul _ r _ := Subtype.ext (smul_zero (A := A) r).symm

/-- Coordinate, valid any degree. -/
def val : (single n A).E i →+ A := (supported (i = n) A).subtype

lemma val_zero_of_ne (x : (single n A).E i) (h : i ≠ n) : val x = 0 := x.2 h

@[ext]
lemma ext {x y : (single n A).E i} (h : val x = val y) : x = y := Subtype.ext h

@[simp] lemma val_smul [Module R A] (r : R) (x : (single n A).E i) :
    val (r • x) = r • val x := rfl

def mk' (x : A) (h : i ≠ n → x = 0) : (single n A).E i := ⟨x, h⟩
@[simp] lemma val_mk' (x : A) (h : i ≠ n → x = 0) : val (mk' x h) = x := rfl

def mk (n : ℤ) : A →+ (single n A).E n where
  toFun x := mk' x fun hn => (hn rfl).elim
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma val_mk (n : ℤ) (x : A) : val (mk n x) = x := rfl
@[simp] lemma mk_val (x : (single n A).E n) : mk n (val x) = x := rfl

@[simp] lemma d (h : i+1=j) : (single n A).d h = 0 := rfl
@[simp] lemma cycle (x : (single n A).E i) : (single n A).Cycle x := rfl
@[simp] lemma bdry (x : (single n A).E i) : (single n A).Bdry x ↔ x = 0 := by
  simp [Bdry, eq_comm]

def map (n : ℤ) (f : A →+ B) : single n A ⟶ₖ single n B where
  f _ := {
    toFun := fun x => mk' (f (val x)) (fun h => by rw [val_zero_of_ne x h, map_zero])
    map_zero' := ext (map_zero f)
    map_add' _ _ := ext (map_add f _ _) }
  comm _ _ := by ext; simp

@[simp] lemma val_map (f : A →+ B) (x : (single n A).E i) :
    val ((map n f).f i x) = f (val x) := rfl
@[simp] lemma map_mk (f : A →+ B) (x : A) :
    (map n f).f n (mk n x) = mk n (f x) := rfl
@[simp] lemma map_id : map n (AddMonoidHom.id A) = Hom.id _ := rfl
@[simp] lemma map_comp (f : A →+ B) (g : B →+ C) :
    map n (g.comp f) = (map n g).comp (map n f) := rfl

def pairing {m l : ℤ} (h : m+n=l) (f : A →+ B →+ C) :
    Pairing (single m A) (single n B) (single l C) where
  f {i j k} g := biAdd
    (fun x y => mk' (f (val x) (val y)) (by
      intro hk
      by_cases hi : i = m
      · rw [val_zero_of_ne y (by omega), map_zero]
      · simp [val_zero_of_ne x hi]))
    (by intros; ext; simp) (by intros; ext; simp)
  leibniz _ _ _ _ _ _ := by ext; simp

@[simp] lemma val_pairing {m l : ℤ} (h : m+n=l) (f : A →+ B →+ C) (g : i+j=k)
    (x : (single m A).E i) (y : (single n B).E j) :
    val ((pairing h f).f g x y) = f (val x) (val y) := rfl

/-- Multiplication pairing. -/
def mul (R : Type*) [Ring R] : Pairing (single 0 R) (single 0 R) (single 0 R) :=
  pairing rfl (biAdd (· * ·) add_mul mul_add)

@[simp] lemma val_mul (g : i+j=k) (x : (single 0 R).E i) (y : (single 0 R).E j) :
    val ((mul R).f g x y) = val x * val y := rfl

end single

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Cx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.EpsRaw.instRing _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.deg0Equiv_symm_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.imAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.im_zero _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_id _root_.OAI.NumberTheory.Transcendence.GA.Eps.map_inc_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairAdd_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairHom_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.pairRing_apply _root_.OAI.NumberTheory.Transcendence.GA.Eps.pair_eta _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_f _root_.OAI.NumberTheory.Transcendence.GA.Eps.proj_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_add _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_eps _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_inc _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_intCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_map _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_mul _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_natCast _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_neg _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_one _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pair _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_pow _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sign _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sub _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_sum _root_.OAI.NumberTheory.Transcendence.GA.Eps.re_zero _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_deg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul_piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.genSL_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_im _root_.OAI.NumberTheory.Transcendence.GA.IsD.graph_re _root_.OAI.NumberTheory.Transcendence.GA.Jet.coe_up _root_.OAI.NumberTheory.Transcendence.GA.Jet.im_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.re_push _root_.OAI.NumberTheory.Transcendence.GA.Jet.δ_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Underlying complex

Bridge between weakly graded total rings and cochain complexes.

* `A.cx` has terms the actual pieces. Elements coerce to the total ring
  (`simp` lemmas here and on `GA.Piece`).
* `φ.cx` is the induced cochain map.
* `A.cup` is multiplication, with `cup_DGA`, `cup_flip`, `φ.cup`.
* `A.scalar f` for `f : R →+* A.constants` is an action through
  multiplication (so mind the ℤ case; see docstring).
* `A.singleMap` induces a cochain map from a ring in degree zero.
-/

section

namespace OAI.NumberTheory.Transcendence.CDGA

/-- Complex on the actual designated pieces. -/
@[implicit_reducible] def cx (A : CDGA) : Cx where
  E i := .of (A.Piece i)
  d := A.diff
  d_d := A.diff_diff

variable {A B C : CDGA} {i j k : ℤ}

instance instCoeOutCarrierECxCarrier : CoeOut (A.cx.E i) A := ⟨GA.Piece.val⟩

instance instCommRingCarrierECxOfNatInt : CommRing (A.cx.E 0) := (inferInstance : CommRing A.deg0)

instance instModuleDeg0CarrierECx : Module A.deg0 (A.cx.E i) := (inferInstance : Module A.deg0 (A.Piece i))

@[ext] lemma e_ext {x y : A.cx.E i} (h : (x : A) = y) : x = y := GA.Piece.ext h

-- These coercion lemmas accompany those for Piece itself, to match
-- discrimination keys when the type is syntactically a Cx term.
@[simp] lemma cx_val_zero : ((0 : A.cx.E i) : A) = 0 := rfl

@[simp] lemma cx_val_add (x y : A.cx.E i) :
    (↑(x + y) : A) = (x : A) + y := rfl

@[simp] lemma cx_val_sub (x y : A.cx.E i) :
    (↑(x - y) : A) = (x : A) - y := rfl

@[simp] lemma cx_val_neg (x : A.cx.E i) : (↑(-x) : A) = -(x : A) := rfl

@[simp] lemma cx_val_one : ((1 : A.cx.E 0) : A) = 1 := rfl

@[simp] lemma cx_val_mul (x y : A.cx.E 0) :
    (↑(x * y) : A) = (x : A) * y := rfl

@[simp] lemma cx_val_nsmul (n : ℕ) (x : A.cx.E i) :
    (↑(n • x) : A) = n • (x : A) := rfl

@[simp] lemma cx_val_zsmul (n : ℤ) (x : A.cx.E i) :
    (↑(n • x) : A) = n • (x : A) := rfl

@[simp] lemma cx_val_sum {ι} (s : Finset ι) (f : ι → A.cx.E i) :
    (↑(∑ k ∈ s, f k) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

@[simp] lemma cx_val_smul (r : A.deg0) (x : A.cx.E i) :
    (↑(r • x) : A) = r • (x : A) := rfl

@[simp] lemma cx_val_d (h : i + 1 = j) (x : A.cx.E i) :
    (A.cx.d h x : A) = A.d x := rfl

/-! ## Cup -/

end OAI.NumberTheory.Transcendence.CDGA

namespace OAI.NumberTheory.Transcendence.CDGA

variable {A B : CDGA} {i j k : ℤ}

/-! ## Scalars -/

variable {R S : Type*} [Ring R] [Ring S]


/-! ## Bounds and concentration -/

namespace only

variable (K : Type*) [CommRing K]

@[simp] lemma d (h : i + 1 = j) : (only K).cx.d h = 0 := rfl

end only

end OAI.NumberTheory.Transcendence.CDGA
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_CDGA_Eps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraCarrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instModulePiece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instSMulPiece
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_base_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_deg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.algebraMap_mem _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.base_smul_piece _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_component _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_power_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.coe_smul _root_.OAI.NumberTheory.Transcendence.GA.Exterior.genSL_apply _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.lift_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_base _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_gen _root_.OAI.NumberTheory.Transcendence.GA.Exterior.map_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_algebraMap _root_.OAI.NumberTheory.Transcendence.GA.Exterior.sign_ι _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_gen_symm _root_.OAI.NumberTheory.Transcendence.GA.Exterior.ι_mem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adjoining one exterior variable

For odd k, `A.Eps hk` is A[ε] with ε of degree k. Use
`Eps.pair A hk a b` for a + ε b (variable on the **left**) and
`Eps.re`, `Eps.im` for the projections.

This uses `TrivSqZeroExt` with the sign-twisted left module structure.
We give its graded universal property.

In particular for k = -1, sections of the projection A[ε] → A encode
candidate differentials d on A (degree +1, signs and Leibniz, not
necessarily square zero; cf. `GA.IsD`). This is useful for constructing d
on presented algebras; d² = 0 can then be checked on generators since
it's a derivation.
-/

section

namespace OAI.NumberTheory.Transcendence.GA

/-! First we construct the graded ring; `EpsRaw` and declarations
in its namespace are implementation details. -/

/-! ## Constructing differentials -/

section
open Eps
variable {A : GA}

lemma Hom.jetD_apply (θ : Hom A A.jet) (x) : θ.jetD x = im (θ.f x) := rfl

end

/-! ## Prolonging ordinary derivations

To extend d on a de Rham algebra one wants a graded ring map into the jet
extension taking functions r to r + ε δr and generators like δr or dlog u
to themselves. We verify here that such an assignment respects Leibniz, log
and chain-rule relations.
-/

namespace Jet

open Eps
variable {A : GA} {R : Type*} [CommRing R] (J : Jet R A)

/-- For relations like δ(α(u)) = α(u) dlog(u). -/
lemma push_log {x : R} {z : A.Piece 1} (h : J.δ x = J.base x • z) :
    up A (J.δ x) = J.push x • up A z := by
  ext
  · simp [h, GA.deg0_smul]
  · simp [h, GA.deg0_smul, mul_assoc, A.mul_self_odd odd_one z.property]

end Jet

end OAI.NumberTheory.Transcendence.GA
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sites presented by points; concrete model of sheaves

For Godement cohomology and its applications throughout OAI.NumberTheory.Transcendence, we use
sites with a specified jointly conservative family of points. The coverage then
needs no separate field: an object is covered iff all its point fibers are.

A sheaf is represented by sets at those points, with a notion of which families
on site objects ("charts") are sections. Besides being quite convenient for
manual proofs about stalks, this model lets us make inverse images, maps of
sites over points, Godement resolutions, etc. **strictly** functorial. This
is useful for computing cohomology on diagrams with minimal casting.

This file gives baseline data structures. Interop with standard mathlib site
notions is provided separately.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v

variable {S : Site}

abbrev AbSh.toSh (A : AbSh S) : Sh S := ⟨_, A.sheets⟩

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Deep_Lisse_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Geom.comp_id _root_.OAI.NumberTheory.Transcendence.Geom.id_comp _root_.OAI.NumberTheory.Transcendence.Geom.pullHom_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pullSections_app _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.res_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.id_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkGlobal_app _root_.OAI.NumberTheory.Transcendence.Sheets.mkSec_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems and the finite path groupoid

In the concrete points-and-sheets model of sheaves,
* `Sheets.IsLocal` says that a sheaf is a local system, i.e. locally constant.
* `Sheets.Lisse` requires in addition that the fibers are finite.
* `Site.FPath` uses these finite local systems, giving the profinite fundamental groupoid.

These notions are used both for topological spaces and for small étale sites,
e.g. in the étale–Betti comparison for suitable families over a curve
(moving the reader/writer data in paper 1).
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

namespace Sheets

/-- The sheaf is a local system: there are frames on a covering. -/
def IsLocal (a : Sheets A) : Prop :=
  ∀ x, ∃ (U : S.Obj) (_ : S.ptOver U x) (e : ∀ y, S.ptOver U y → (A x ≃ A y)),
    ∀ i, a.Good (fun y v => e y v i)

/-- Finite local system. -/
structure Lisse (a : Sheets A) : Prop where
  isLocal : a.IsLocal
  finite (x : S.pt) : Finite (A x)

theorem IsLocal.of_map (ha : a.IsLocal) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.IsLocal := by
  intro x
  obtain ⟨U, u, t, ht⟩ := ha x
  exact ⟨U, u, fun y v => (e x).symm.trans ((t y v).trans (e y)), fun i => he (ht _)⟩

theorem Lisse.of_map (ha : a.Lisse) (e : ∀ x, A x ≃ B x)
    (he : a.Map b (fun x => e x)) : b.Lisse where
  isLocal := ha.isLocal.of_map e he
  finite x := have := ha.finite x; Finite.of_equiv _ (e x)

variable {U V : S.Obj} {I : Type*} {J : Type*}

/-- Transport along equivalences of stalks. -/
def reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) : Sheets B where
  Good s := a.Good (fun p x => (e p).symm (s p x))
  res f _ h := a.res f h
  locality h := a.locality h
  exists_good {p} i := by
    obtain ⟨U, x, s, hs, eq⟩ := a.exists_good ((e p).symm i)
    exact ⟨U, x, fun q y => e q (s q y), by simpa, by simp [eq]⟩
  local_eq hs ht _ x eq := by
    obtain ⟨V, y, f, hy, h⟩ := a.local_eq hs ht x (by rw [eq])
    exact ⟨V, y, f, hy, fun q z => (e q).symm.injective (h q z)⟩

theorem map_reindex (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    a.Map (a.reindex e) (fun p => e p) := by
  intro U s hs
  change a.Good (fun p x => (e p).symm (e p (s p x)))
  simpa

theorem map_reindex_symm (a : Sheets A) (e : ∀ p, A p ≃ B p) :
    (a.reindex e).Map a (fun p => (e p).symm) := fun _ _ hs => hs

theorem Lisse.reindex (ha : a.Lisse) (e : ∀ p, A p ≃ B p) : (a.reindex e).Lisse :=
  ha.of_map e (a.map_reindex e)

end Sheets

namespace Site

/-- Fiberwise skeleton test. Avoids universe growth of finite paths. -/
structure FTest (S : Site.{u}) where
  size : S.pt → ℕ
  sheets : Sheets (fun p => Fin (size p))
  isLocal : sheets.IsLocal

abbrev FTest.obj (T : FTest S) (p : S.pt) := Fin (T.size p)

/-- The profinite path groupoid, using finite local systems.
Extended to any universe of coefficients by `FPath.tr`. -/
structure FPath (S : Site.{u}) (x y : S.pt) where
  test (T : FTest S) : T.obj x ≃ T.obj y
  natural {T R : FTest S} (f : T.sheets.Hom R.sheets) (i : T.obj x) :
    test R (f x i) = f y (test T i)
end Site

namespace Sheets.Lisse

/-- Choose a skeleton test presenting the sheaf. -/
structure Model (a : Sheets A) where
  test : S.FTest
  equiv (p : S.pt) : A p ≃ test.obj p
  to_map : a.Map test.sheets (fun p => equiv p)
  from_map : test.sheets.Map a (fun p => (equiv p).symm)

theorem nonempty_model (ha : a.Lisse) : Nonempty (Model a) := by
  have := ha.finite
  choose n e using fun p => Finite.exists_equiv_fin (A p)
  let e' := fun p => (e p).some
  exact ⟨⟨⟨n, a.reindex e', (ha.reindex e').isLocal⟩, e', a.map_reindex _, a.map_reindex_symm _⟩⟩

def model (ha : a.Lisse) : Model a := ha.nonempty_model.some

end Sheets.Lisse

namespace Site.FPath

variable {x y z w : S.pt}

/-- Transport the fibers of a finite local system. -/
def tr (g : S.FPath x y) (ha : a.Lisse) : A x ≃ A y :=
  (ha.model.equiv x).trans ((g.test ha.model.test).trans (ha.model.equiv y).symm)

protected def symm (g : S.FPath x y) : S.FPath y x where
  test T := (g.test T).symm
  natural f i := by rw [Equiv.symm_apply_eq, natural, Equiv.apply_symm_apply]

@[simp]
theorem tr_symm (g : S.FPath x y) (ha : a.Lisse) : g.symm.tr ha = (g.tr ha).symm := rfl

@[simp] theorem symm_symm (g : S.FPath x y) : g.symm.symm = g := rfl

end Site.FPath

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Atlas
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a terminal object from charts

Consider a property of test maps `Y → X` that is local on the source,
e.g. making a particular ideal Cartier. We want a terminal object among
tests. Sometimes it's easier to construct terminal objects on an atlas,
i.e., on each of a family of open conditions on tests.

We'll glue using Mathlib's colimit for locally directed systems of opens,
indexed by finite conjunctions of the conditions.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TerminalAtlas
universe u

variable {X Y Z W : Scheme.{u}}

variable {P : Problem X}

instance instLECondition : LE (Condition P) where
  le C D := ∀ ⦃Y : Scheme.{u}⦄ ⦃f : Y ⟶ X⦄, P.good f → ∀ y, C.atPoint f y → D.atPoint f y

instance instPreorderCondition : Preorder (Condition P) where
  le_refl _ := fun _ _ _ _ h ↦ h
  le_trans _ _ _ h k := fun _ _ hf y hy ↦ k hf y (h hf y hy)

instance instOrderTopCondition : OrderTop (Condition P) where
  top := { atPoint := fun _ _ ↦ True
           isOpen := fun _ ↦ isOpen_univ
           natural := fun _ _ _ _ _ ↦ Iff.rfl }
  le_top _ := fun _ _ _ _ _ ↦ trivial

def Condition.locus (C : Condition P) {f : Y ⟶ X} (hf : P.good f) : Y.Opens :=
  ⟨_, C.isOpen hf⟩

lemma Condition.atPoint_locus {C : Condition P} {p : Y ⟶ X} (h : P.good p)
    (U : Y.Opens) (hU : ∀ y ∈ U, C.atPoint p y) (z : U.toScheme) :
    C.atPoint (U.ι ≫ p) z :=
  (C.natural h (P.comp_open U.ι h) _ rfl z).mp (hU z.1 z.2)

namespace Final

variable {C D : Condition P} {p : Y ⟶ X} {q : Z ⟶ X}

lemma unique (hp : Final D p) (h : P.good q) {g g' : Z ⟶ Y}
    (hg : g ≫ p = q) (hg' : g' ≫ p = q) : g = g' :=
  (hp.lift _ h (fun z ↦ (D.natural hp.good h g hg z).mp (hp.holds _))).unique hg hg'

lemma isIso (hp : Final C p) (hq : Final C q) (g : Z ⟶ Y)
    (hg : g ≫ p = q) : IsIso g := by
  obtain ⟨k,hk,-⟩ := hq.lift _ hp.good hp.holds
  exact ⟨k, hq.unique hq.good (by rw [Category.assoc, hk, hg]) (Category.id_comp _),
    hp.unique hp.good (by rw [Category.assoc, hg, hk]) (Category.id_comp _)⟩

lemma restrict (hp : Final D p) (e : C ≤ D) :
    Final C ((C.locus hp.good).ι ≫ p) := by
  let U := C.locus hp.good
  refine ⟨P.comp_open U.ι hp.good, Condition.atPoint_locus hp.good U (fun _ ↦ id), ?_⟩
  intro T f hf hc
  obtain ⟨g,hg,-⟩ := hp.lift f hf fun t ↦ e hf t (hc t)
  have hr : Set.range g ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    exact (C.natural hp.good hf g hg t).mpr (hc t)
  refine ⟨IsOpenImmersion.lift U.ι g hr, ?_, ?_⟩
  · exact (IsOpenImmersion.lift_fac_assoc _ _ hr _).trans hg
  · intro k hk
    rw [← cancel_mono U.ι, IsOpenImmersion.lift_fac]
    exact hp.unique hf (by rw [Category.assoc]; exact hk) hg

lemma inclusion (hp : Final D p) (hq : Final C q) (e : C ≤ D)
    (g : Z ⟶ Y) (hg : g ≫ p = q) :
    IsOpenImmersion g ∧ ∀ y : Y, y ∈ Set.range g ↔ C.atPoint p y := by
  let U := C.locus hp.good
  have hu : Final C (U.ι ≫ p) := hp.restrict e
  obtain ⟨s,hs,-⟩ := hq.lift _ hu.good hu.holds
  have := hq.isIso hu s hs
  have h : s ≫ g = U.ι :=
    hp.unique hu.good (by rw [Category.assoc, hg]; exact hs) rfl
  refine ⟨?_, fun y ↦ ⟨?_,?_⟩⟩
  · rw [← show inv s ≫ U.ι = g by nth_rw 1 [← h]; rw [IsIso.inv_hom_id_assoc]]
    infer_instance
  · rintro ⟨z,rfl⟩
    exact (C.natural hp.good hq.good g hg z).mpr (hq.holds z)
  · intro hy
    refine ⟨s ⟨y,hy⟩, ?_⟩
    erw [← Scheme.Hom.comp_apply, h]
    rfl

end Final

lemma lift_through_chart {C : Condition P} (p : Y ⟶ X) (hp : P.good p)
    (i : W ⟶ Y) [IsOpenImmersion i] (hi : Final C (i ≫ p))
    (hr : ∀ y, C.atPoint p y → y ∈ Set.range i)
    (f : Z ⟶ X) (hf : P.good f) (hc : ∀ z, C.atPoint f z) : ∃! g, g ≫ p = f := by
  obtain ⟨k,hk,-⟩ := hi.lift f hf hc
  refine ⟨k ≫ i, (Category.assoc _ _ _).trans hk, fun g hg ↦ ?_⟩
  have sub : Set.range g ⊆ Set.range i := by
    rintro _ ⟨z,rfl⟩
    exact hr _ ((C.natural hp hf g hg z).mpr (hc z))
  have h := hi.unique hf hk ((IsOpenImmersion.lift_fac_assoc i g sub p).trans hg)
  rw [h, IsOpenImmersion.lift_fac]

variable {ι : Type u} (C : ι → Condition P)

def Covers : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (p : Y ⟶ X), P.good p → ∀ y, ∃ i, (C i).atPoint p y

def cover (cov : Covers C) {p : Y ⟶ X} (hp : P.good p) : Y.OpenCover :=
  Y.openCoverOfIsOpenCover (fun i ↦ (C i).locus hp) (by
    apply top_le_iff.mp
    intro y _
    obtain ⟨i,h⟩ := cov p hp y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i,h⟩)

lemma final_of_local (cov : Covers C) {p : Y ⟶ X} (hp : P.good p)
    (h : ∀ i ⦃Z : Scheme.{u}⦄ (f : Z ⟶ X), P.good f →
      (∀ z, (C i).atPoint f z) → ∃! g, g ≫ p = f) :
    Final (P := P) ⊤ p := by
  have aux {Z : Scheme.{u}} (f : Z ⟶ X) (hf : P.good f) (i : (cover C cov hf).I₀) :=
    h i _ (P.comp_open ((cover C cov hf).f i) hf)
      (Condition.atPoint_locus hf ((C i).locus hf) fun _ ↦ id)
  have uniq {Z : Scheme.{u}} {f : Z ⟶ X} (hf : P.good f) {g g' : Z ⟶ Y}
      (hg : g ≫ p = f) (hg' : g' ≫ p = f) : g = g' :=
    (cover C cov hf).hom_ext _ _ fun i ↦ (aux f hf i).unique
      (by rw [Category.assoc, hg]) (by rw [Category.assoc, hg'])
  refine ⟨hp, fun _ ↦ trivial, ?_⟩
  intro Z f hf _
  suffices ∃ g, g ≫ p = f by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,hg,fun _ h ↦ uniq hf h hg⟩
  let 𝒰 := cover C cov hf
  have hex (i : 𝒰.I₀) : ∃ g : 𝒰.X i ⟶ Y, g ≫ p = 𝒰.f i ≫ f := (aux f hf i).exists
  choose g hg using hex
  have he (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd _ _ ≫ g j :=
    uniq (P.comp_open (pullback.fst _ _) (P.comp_open (𝒰.f i) hf))
      (by rw [Category.assoc, hg])
      (by rw [Category.assoc, hg, pullback.condition_assoc])
  exact ⟨𝒰.glueMorphisms g he, 𝒰.hom_ext _ _ fun i ↦
    (𝒰.ι_glueMorphisms_assoc _ _ _ _).trans (hg i)⟩

/-- The condition admits a terminal test. -/
def HasFinal (D : Condition P) : Prop :=
  ∃ (Y : Scheme.{u}) (p : Y ⟶ X), Final D p

lemma HasFinal.mono {C D : Condition P} (h : HasFinal D) (e : C ≤ D) : HasFinal C := by
  obtain ⟨_,_,hp⟩ := h
  exact ⟨_,_,hp.restrict e⟩

section gluing
variable [Preorder ι]

lemma exists_diagram (mon : Monotone C) (final : ∀ i, HasFinal (C i)) :
    ∃ (F : ι ⥤ Scheme.{u}) (p : ∀ i, F.obj i ⟶ X),
      (∀ i, Final (C i) (p i)) ∧ ∀ {i j} (e : i ⟶ j), F.map e ≫ p j = p i := by
  choose U p hp using final
  choose g hg using fun (i j : ι) (e : i ⟶ j) ↦
    ((hp j).lift _ (hp i).good (fun x ↦ mon e.le (hp i).good x ((hp i).holds x))).exists
  exact ⟨{ obj := U
           map := g _ _
           map_id := fun i ↦ (hp i).unique (hp i).good (hg _ _ _) (Category.id_comp _)
           map_comp := fun {i _ k} _ _ ↦ (hp k).unique (hp i).good
             (hg _ _ _) (by rw [Category.assoc, hg, hg]) },
    p,hp,fun e ↦ hg _ _ e⟩

lemma hasFinal_of_locallyDirected (mon : Monotone C) (cov : Covers C)
    (final : ∀ i, HasFinal (C i))
    (refinePoint : ∀ i j ⦃Y : Scheme.{u}⦄ (p : Y ⟶ X), P.good p →
      ∀ y, (C i).atPoint p y → (C j).atPoint p y →
        ∃ l, l ≤ i ∧ l ≤ j ∧ (C l).atPoint p y) :
    HasFinal (P := P) ⊤ := by
  obtain ⟨F,p,hp,naturality⟩ := exists_diagram C mon final
  have incl {i j} (e : i ⟶ j) :=
    (hp j).inclusion (hp i) (mon e.le) _ (naturality e)
  have {i j} (e : i ⟶ j) := (incl e).1
  have refinement (i j : ι) (x : F.obj i) (hx : (C j).atPoint (p i) x) :
      ∃ (l : ι) (a : l ⟶ i) (_ : l ⟶ j), x ∈ Set.range (F.map a) := by
    obtain ⟨l,hi,hj,hl⟩ := refinePoint i j _ (hp i).good x ((hp i).holds x) hx
    exact ⟨l,homOfLE hi,homOfLE hj, ((incl _).2 x).mpr hl⟩
  have := isLocallyDirected F (fun {i j _} ei ej x y he ↦
    refinement i j x (((C j).natural (hp _).good (hp i).good _ (naturality ei) x).mp (by
      rw [he]
      exact ((incl ej).2 _).mp ⟨y,rfl⟩)))
  let cone : Cocone F :=
    ⟨X,⟨p,fun _ _ e ↦ (naturality e).trans (Category.comp_id _).symm⟩⟩
  let q : colimit F ⟶ X := colimit.desc F cone
  have w i : colimit.ι F i ≫ q = p i := colimit.ι_desc cone i
  have hq : P.good q := by
    refine P.of_local q fun y ↦ ?_
    obtain ⟨i,x,hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
    exact ⟨_,colimit.ι F i,inferInstance,⟨x,hx⟩, (w i).symm ▸ (hp i).good⟩
  refine ⟨_,q,final_of_local C cov hq fun j _ f hf hc ↦
    lift_through_chart q hq (colimit.ι F j) ((w j).symm ▸ hp j) ?_ f hf hc⟩
  intro y hy
  obtain ⟨i,x,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F y
  obtain ⟨l,a,b,z,rfl⟩ := refinement i j x
    (((C j).natural hq (hp i).good _ (w i) x).mp hy)
  exact ⟨F.map b z, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    colimit.w, colimit.w]⟩

end gluing

def conjunction (s : Finset ι) : Condition P where
  atPoint p y := ∀ i ∈ s, (C i).atPoint p y
  isOpen hp := by
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun i _ ↦ (C i).isOpen hp
  natural hf hg k e z :=
    forall_congr' fun i ↦ forall_congr' fun _ ↦ (C i).natural hf hg k e z

/-- Gluing a terminal test from terminal charts. -/
theorem hasFinal (cov : Covers C) (final : ∀ i, HasFinal (C i)) :
    HasFinal (P := P) ⊤ := by
  classical
  let D (s : {s : Finset ι // s.Nonempty}ᵒᵈ) := conjunction C s.1
  apply hasFinal_of_locallyDirected D
  · intro s t h _ _ _ _ hy i hi
    exact hy i (h hi)
  · intro _ p hp y
    obtain ⟨i,h⟩ := cov p hp y
    exact ⟨⟨{i},Finset.singleton_nonempty _⟩, fun j hj ↦ (Finset.mem_singleton.mp hj).symm ▸ h⟩
  · rintro ⟨s,i,hi⟩
    exact (final i).mono (fun _ _ _ _ h ↦ h i hi)
  · rintro ⟨s,hs⟩ ⟨t,_⟩ _ _ _ _ h k
    exact ⟨⟨s ∪ t, hs.mono Finset.subset_union_left⟩, Finset.subset_union_left,
      Finset.subset_union_right, fun i hi ↦ (Finset.mem_union.mp hi).elim (h i) (k i)⟩

end OAI.NumberTheory.Transcendence.TerminalAtlas
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Stalk
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise regular functions on a scheme

We use Mathlib's scheme and structure sheaf unchanged. For faster elaboration,
`X.Os x` is a short synonym for the stalk of the structure sheaf at `x`.
We also work pointwise: a raw function (`X.Raw`) assigns each point an arbitrary
element of its stalk. There is a local predicate `X.RegAt` of regularity at a point.
-/

section
noncomputable section
namespace AlgebraicGeometry.Scheme
universe u
open CategoryTheory Filter Topology

variable (X : Scheme.{u})

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

namespace Hom

instance instIsLocalHomOsRingHomMapOs' (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)

end Hom

variable (X)

variable {X} {x : X} {s t : X.Raw}

variable {U : Set X}

lemma RegAt.sub (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s - t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a - b, fun y hy ↦ by rw [Pi.sub_apply, ha y hy, hb y hy, map_sub]⟩

variable (X)

def regAtSubring (x : X) : Subring X.Raw where
  carrier := {s | X.RegAt x s}
  zero_mem' := X.regAt_zero x
  one_mem' := X.regAt_one x
  add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  neg_mem' := RegAt.neg

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

namespace IdealSheafData

section QC

variable {x : X} {I I' : IdealFamily X} {U V : X.Opens}

lemma QCAt.eventually (h : QCAt x I) : ∀ᶠ y in 𝓝 x, QCAt y I := by
  obtain ⟨W,hx,J,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,J,h⟩

end QC

end IdealSheafData

open IdealSheafData

namespace IdealSheafData

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

@[simp] lemma comap_pow (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n :=
  ext_stalk fun _ ↦ by simp [Ideal.map_pow]

end IdealSheafData

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_FG
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

lemma QCAt.fgAt [IsLocallyNoetherian X] (h : QCAt x I) : FGAt x I := by
  obtain ⟨W,hx,-,K,h⟩ := h.exists_affine_nhds (eventually_true _)
  have := IsLocallyNoetherian.component_noetherian W
  exact ⟨W,hx,K, IsNoetherian.noetherian _, h⟩

lemma fgAt_bot (x : X) : FGAt x (fun _ ↦ ⊥) :=
  ⟨⊤, trivial, ⊥, Submodule.fg_bot, fun _ _ ↦ Ideal.map_bot⟩

end FGAt

section FG

variable {I J : X.IdealSheafData}

lemma fg (I : X.IdealSheafData) [IsLocallyNoetherian X] : I.FG :=
  fg_iff.mpr fun x ↦ (I.qcAt_stalk x).fgAt

lemma fg_top : (⊤ : X.IdealSheafData).FG := fun _ ↦ Ideal.fg_top _

lemma FG.mul (h : I.FG) (h' : J.FG) : (I * J).FG :=
  fun U ↦ (h U).mul (h' U)

end FG

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

namespace PrincipalCartier
variable {I J : Ideal R}

lemma top : PrincipalCartier (⊤ : Ideal R) :=
  ⟨1, one_mem _, Ideal.span_singleton_one.symm⟩

lemma mul (h : PrincipalCartier I) (h' : PrincipalCartier J) : PrincipalCartier (I * J) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_, mul_mem ha hb, Ideal.span_singleton_mul_span_singleton _ _⟩

end PrincipalCartier

end principal

section Cartier

variable {I J : X.IdealSheafData}

lemma isCartier_top : (⊤ : X.IdealSheafData).IsCartier := by
  refine ⟨fg_top, fun x ↦ ?_⟩
  rw [stalk_top]
  exact PrincipalCartier.top

lemma IsCartier.mul (h : I.IsCartier) (h' : J.IsCartier) : (I * J).IsCartier := by
  refine ⟨h.fg.mul h'.fg, fun x ↦ ?_⟩
  rw [stalk_mul]
  exact (h.principal x).mul (h'.principal x)

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowups

Universal-property predicate `Scheme.IdealSheafData.IsBlowup`.
Formal consequences like compatibility with flat base change,
and the chart criterion for maps from affine pieces to a blowup.
-/

section
noncomputable section

open CategoryTheory Limits
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y Z W : Scheme.{u}}

lemma isBlowup_iff (I : X.IdealSheafData) (p : Y ⟶ X) :
    I.IsBlowup p ↔ Final (P := I.blowupProblem) ⊤ p := by
  exact ⟨fun h ↦ ⟨h.isCartier, fun _ ↦ trivial, fun f hf _ ↦ h.universal f hf⟩,
    fun h ↦ ⟨h.good, fun f hf ↦ h.lift f hf (fun _ ↦ trivial)⟩⟩

variable {I : X.IdealSheafData} {p : Y ⟶ X}

namespace IsBlowup

lemma final (h : I.IsBlowup p) : Final (P := I.blowupProblem) ⊤ p :=
  (isBlowup_iff ..).mp h

lemma isIso (h : I.IsBlowup p) {q : Z ⟶ X} (hq : I.IsBlowup q)
    (g : Z ⟶ Y) (hg : g ≫ p = q) : IsIso g :=
  h.final.isIso hq.final g hg

lemma id (h : I.IsCartier) : I.IsBlowup (𝟙 X) :=
  ⟨by rwa [comap_id], fun f _ ↦ ⟨f, Category.comp_id _, fun g hg ↦
    (Category.comp_id g).symm.trans hg⟩⟩

lemma isIso_of_isCartier (hp : I.IsBlowup p) (h : I.IsCartier) : IsIso p :=
  (id h).isIso hp p (Category.comp_id _)

lemma isPullback_of_snd {g : Z ⟶ X} {i : W ⟶ Y} {q : W ⟶ Z}
    (h : (I.comap g).IsBlowup (pullback.snd p g)) (h' : (I.comap g).IsBlowup q)
    (e : i ≫ p = q ≫ g) : IsPullback i q p g := by
  have := h.isIso h' _ (pullback.lift_snd i q e)
  exact .of_iso_pullback ⟨e⟩ (asIso (pullback.lift i q e))
    (pullback.lift_fst i q e) (pullback.lift_snd i q e)

end IsBlowup

namespace Blowup

variable (I)

/-- Test maps landing in an open subscheme. -/
def overOpen (i : Z ⟶ X) [IsOpenImmersion i] : Condition I.blowupProblem where
  atPoint p y := p y ∈ Set.range i
  isOpen {Y p} _ := i.isOpenEmbedding.isOpen_range.preimage p.continuous
  natural _ _ _ e _ := by cases e; rfl

lemma covers_openCover (𝒰 : OpenCover.{u} X) : Covers (fun i ↦ overOpen I (𝒰.f i)) :=
  fun _ p _ y ↦ 𝒰.exists_eq (p y)

end Blowup

open Blowup

variable {K : X.IdealSheafData}

namespace IsBlowup

/-- Chart open where the pullback is generated by a subideal. -/
def chart (h : I.IsBlowup p) (hle : K ≤ I) : Y.Opens :=
  (chartCondition hle).locus h.final.good

end IsBlowup

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points valued in a local ring

Here we spell out a working interface between points (`X.pt`) and stalks
(`X.Os`), including evaluation of raw functions and regularity. The results
are classical; we build directly on Mathlib's `fromSpecStalk` API.

`x.support` (for `x : X.pt A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `X.ptOs y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

/-! ## Raw coordinates for spectra -/

namespace Scheme.Hom

lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    (f ≫ g).spCoord r = f.rawMap (g.spCoord r) := by
  rw [spCoord_def, comp_rawMap]; rfl

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Sp
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal sheaves on the spectrum of a ring

`Sp.ideal` passes from ideals to ideal sheaves.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Sp

universe u
variable {A B : Type u} [CommRing A] [CommRing B]

open Scheme IdealSheafData

lemma coe_support_ideal (I : Ideal A) :
    ((Sp.ideal I).support : Set (Sp A)) = PrimeSpectrum.zeroLocus I := by
  rw [ideal_eq, coe_support_ofIdealTop, Spec_zeroLocus]
  congr 1
  ext x
  change (ΓSpecIso (.of A)).hom ((ΓSpecIso (.of A)).inv x) ∈ I ↔ x ∈ I
  rw [Iso.inv_hom_id_apply]

lemma mem_support_ideal (I : Ideal A) (x : Sp A) :
    x ∈ (Sp.ideal I).support ↔ I ≤ x.asIdeal := by
  change x ∈ ((Sp.ideal I).support : Set (Sp A)) ↔ _
  rw [coe_support_ideal]
  rfl

end AlgebraicGeometry.Sp
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Construction
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Construction of blowups

Existence and affine chart description, by gluing terminal charts. No
separatedness, Noetherian, or even finite generation hypotheses.

* `IsBlowup.chartSpec`: spectrum of a blowup ring maps openly to blowup.
* `IsBlowup.isAffineOpen_stdChart`: standard affine opens.
* `IdealSheafData.blowup`: a chosen model.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors
open OAI.NumberTheory.Transcendence.TerminalAtlas

namespace AlgebraicGeometry

universe u
variable {R B : Type u} [CommRing R] [CommRing B]
variable {X Y : Scheme.{u}}

open Scheme Scheme.IdealSheafData

namespace Scheme.IdealSheafData

namespace Blowup

lemma iSup_sp_ideal {ι : Type*} (s : ι → R) {I : Ideal R}
    (h : Ideal.span (Set.range s) = I) :
    (⨆ i, Sp.ideal (Ideal.span {s i})) = Sp.ideal I := by
  rw [← h, Ideal.span_range_eq_iSup]
  exact (Sp.ideal.toOrderIso.map_iSup (fun i ↦ Ideal.span {s i})).symm

end Blowup

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Point
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating ideal sheaves at points -/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

open Scheme IdealSheafData

namespace Sp

lemma ideal_injective : Function.Injective (ideal (A := A)) :=
  ideal.injective

end Sp

namespace Scheme.IdealSheafData

variable (I J : X.IdealSheafData)

variable [IsLocalRing A]

lemma eval_ne_top_iff (a : X.pt A) :
    I.eval a ≠ ⊤ ↔ a.support ∈ I.support := by
  let x : Sp A := IsLocalRing.closedPoint A
  have : a.support ∈ I.support ↔
      x ∈ (I.comap a.hom).support := by
    rw [support_comap]; rfl
  rw [this, ← ideal_eval, Sp.mem_support_ideal]
  exact ⟨IsLocalRing.le_maximalIdeal, fun h => ne_top_of_le_ne_top x.isPrime.ne_top h⟩

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinate systems and smoothness

AG foundation; predicates at a point. Based on fp + formal smoothness
and fp + formal étaleness; globally prefer `AlgebraicGeometry.Smooth`
and `AlgebraicGeometry.Etale`.
-/

section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Relative dimension (used at smooth points). -/
def rdim (f : X ⟶ S) (x : X) : ℕ :=
  (f.mapOs x).rdim

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingBasic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, formal algebra

Using infinitesimal lifting to reason about relative coordinate systems
at the level of rings. We also use `UnramCoord` for the uniqueness property.
A `FormalChart` asserts both `FormalCoord` and `UnramCoord`.

`FormalCoord.lift` works for any nilpotent thickening; `UnramCoord.ext`
gives uniqueness. Conversely `FormalCoord.of_lift`, `UnramCoord.of_ext`
require only square-zero extensions of the given ring itself.

`FormalCoord.comp` etc.: argument order follows `FormallySmooth.comp`
(first hypothesis for the first hom, then the second). Also
`FormalCoord.postcomp` (second factor just formally smooth),
`FormalCoord.precomp` (first factor just formally smooth),
`FormalCoord.of_comp` (first factor has uniqueness for some coordinates).
-/

section
noncomputable section

namespace RingHom

universe u v w

open Function

variable {R : Type u} {A : Type v} {B C : Type*}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  {f : R →+* A} {g : A →+* B}

variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial

lemma FormalChart.formallySmooth (h : f.FormalChart z) : f.FormallySmooth :=
  h.formalCoord.formallySmooth

lemma UnramCoord.postcomp (hf : f.UnramCoord z) (hg : g.FormallyUnramified) :
    (g.comp f).UnramCoord (g ∘ z) := by
  unfold UnramCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyUnramified
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma UnramCoord.of_comp (h : (g.comp f).UnramCoord (Sum.elim (g ∘ z) t)) :
    g.UnramCoord t :=
  of_ext fun _ _ _ sq _ _ ha hb hab he ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm)
    (by rw [← RingHom.comp_assoc, hab, RingHom.comp_assoc])
    (Sum.rec (fun i ↦ RingHom.congr_fun hab (z i)) he)

section Quotient

variable {w : κ → A}

/-- Killing some coordinates. -/
lemma FormalCoord.quotient (h : f.FormalCoord (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalCoord (g ∘ w) := by
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  have hz (i) : g (z i) = 0 :=
    show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨a, hp, hr', he⟩ := h.lift surj ⟨2, sq⟩ hr (Sum.elim 0 v)
    (Sum.rec (fun i ↦ (map_zero p).trans (hz i).symm) hv)
  have ha : ker g ≤ ker a := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact he (.inl i)
  let b := g.liftOfSurjective hg ⟨a, ha⟩
  have hb : b.comp g = a := g.liftOfSurjective_comp ..
  exact ⟨b, (RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, hb, hp]; rfl),
    by rw [← RingHom.comp_assoc, hb, hr'], fun j ↦
      (RingHom.congr_fun hb (w j)).trans (he (.inr j))⟩

lemma UnramCoord.quotient (h : f.UnramCoord (Sum.elim z w))
    (hg : g.FormallyUnramified) (hz : ∀ i, g (z i) = 0) :
    (g.comp f).UnramCoord (g ∘ w) := by
  refine of_ext fun D _ p sq a b ha hb hab hw ↦ ?_
  refine (h.postcomp hg).ext ⟨2, sq⟩ (ha.trans hb.symm) hab (Sum.rec (fun i ↦ ?_) hw)
  simp [hz]

lemma FormalChart.quotient (h : f.FormalChart (Sum.elim z w))
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormalChart (g ∘ w) :=
  formalChart_iff.mpr ⟨h.formalCoord.quotient hg hk, h.unramCoord.quotient (.of_surjective hg)
    fun i ↦ show z i ∈ ker g from hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩

lemma FormalCoord.formallySmooth_quotient (h : f.FormalCoord z)
    (hg : Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    (g.comp f).FormallySmooth := by
  have hh : f.FormalCoord (Sum.elim z Empty.elim) := by
    convert h.restrict (Equiv.sumEmpty ι Empty).injective using 1
    all_goals try with_reducible_and_instances rfl
    exact funext (Sum.rec (fun _ ↦ rfl) isEmptyElim)
  exact formalCoord_empty.mp (hh.quotient hg hk)

end Quotient

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

lemma FPAt.eventually (h : f.FPAt x) : ∀ᶠ y in 𝓝 x, f.FPAt y := by
  obtain ⟨U, hx, hU⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun y hy ↦ ⟨U, hy, hU⟩

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

lemma exists_affineSpace_on_of_coord [Finite n] (U : X.Opens) (z : n → X.Raw)
    (hz : ∀ i, X.RegOn U (z i)) (h : ∀ y ∈ U, f.Coord y (fun i ↦ z i y)) :
    ∃ a : U.toScheme ⟶ 𝔸(n; S), Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨a, he, ha⟩ := f.exists_affineSpace_on U hz
  exact ⟨a, smooth_iff_forall_smoothAt.mpr (fun y ↦
    (coord_iff_affineSpace U.ι a he ha y).mp (h _ y.property)), he, ha⟩

lemma Coord.exists_affineSpace_raw [Finite n] (z : n → X.Raw)
    (h : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(n; S), Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
        ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨U, hx, hU, hzU⟩ := exists_open_reg (h.eventually z hz) hz
  exact ⟨U, hx, exists_affineSpace_on_of_coord U z hzU hU⟩

lemma Coord.exists_affineSpace [Finite n] {z : n → X.Os x} (h : f.Coord x z) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) ⟨x, hx⟩ = U.ι.mapOs ⟨x, hx⟩ (z i) := by
  choose t ht et using fun i ↦ X.exists_regAt (z i)
  rw [← funext et] at h ⊢
  obtain ⟨U, hx, a, ha, he, hc⟩ := h.exists_affineSpace_raw t ht
  exact ⟨U, hx, a, ha, he, fun i ↦ congrFun (hc i) _⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Smooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothly generated ideals -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}

open IdealSheafData

/-- The ideal is locally cut out by relative coordinates.
Ambient smoothness required only on the support. -/
structure SmoothIdeal (f : X ⟶ S) (I : X.IdealSheafData) : Prop where
  fg : I.FG
  coord : ∀ x ∈ I.support, ∃ (ι : Type u) (_ : Finite ι) (z : ι → X.Os x),
    f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z)

variable {I : X.IdealSheafData}

lemma SmoothIdeal.smoothAt (h : f.SmoothIdeal I) (hx : x ∈ I.support) :
    f.SmoothAt x := by
  obtain ⟨_,_,_,hc,-⟩ := h.coord x hx
  exact hc.smoothAt

variable {Y T : Scheme.{u}}

lemma Coord.smoothIdeal_coord {ι : Type*} [Finite ι] {z : ι → X.Os x}
    (h : f.Coord x z) (e : I.stalk x = Ideal.span (Set.range z)) :
    ∃ (ι : Type u) (_ : Finite ι) (z : ι → X.Os x),
      f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z) := by
  let b := (equivShrink.{u} ι).symm
  exact ⟨_,Finite.of_injective _ b.injective,z ∘ b,h.reindex b,by
    rw [Set.range_comp, b.surjective.range_eq, Set.image_univ, e]⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Blowup_Smooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Blowing up smooth centers

Local chart formula and compatibility with changing the parameter base.
The chart proof reduces by smooth pullback to affine space.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

open AffineSpace

universe u

variable {S X Y : Scheme.{u}} {I : X.IdealSheafData} {p : Y ⟶ X}
  {f : X ⟶ S}

section

/-- Existence of a coordinate system related to a given tuple by
some blowup substitution. If `P`, required to be full coordinates. -/
def BC {ι : Type*} (f : X ⟶ S) (x : X) (C : Set ι)
    (z : ι → X.Os x) (P : Prop) : Prop :=
  ∃ i ∈ C, ∃ w, blowCoords C i w = z ∧ f.Coord x w ∧ (P → f.Chart x w)

lemma BC.precomp {ι : Type*} {C : Set ι} {g : Y ⟶ X} {y : Y} {P : Prop}
    {z : ι → X.Os (g y)} (h : BC f (g y) C z P)
    (hg : g.SmoothAt y) (he : P → g.EtaleAt y) :
    BC (g ≫ f) y C (g.mapOs y ∘ z) P := by
  obtain ⟨i,hi,w,rfl,hc,hf⟩ := h
  exact ⟨i,hi,_,funext fun j ↦ (map_blowCoords ..).symm,
    hc.precomp hg, fun hp ↦ (hf hp).precomp (he hp)⟩

end

variable {X' Y' : Scheme.{u}} {p' : Y' ⟶ X'}

variable {ι : Type*} [Finite ι] {C : Set ι}

omit [Finite ι] in
lemma exceptional_of_blowCoords (y : Y) {z : ι → X.Os (p y)}
    (hI : I.stalk (p y) = Ideal.span (Set.range fun j : C ↦ z j.val))
    {i : ι} (hi : i ∈ C) {w : ι → Y.Os y} (e : blowCoords C i w = p.mapOs y ∘ z) :
    (I.comap p).stalk y = Ideal.span {w i} := by
  rw [stalk_comap, hI, Ideal.map_span, ← Set.range_comp, ← span_blowCoords C hi w, e]
  rfl

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Shift
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree change and shift

`(X.shift n).E i` is definitionally `X.E (i+n)`. However, use `shift.val`,
`shift.mk` rather than quietly exploiting the definitional equality:
that way rewriting and the simplifier know which complex each term belongs to.
-/

section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {i j k l : ℤ}
  {R S : Type*} [Ring R] [Ring S]

/-! ## Degree transports -/

def reindex (X : Cx) (h : i = j) : X.E i →+ X.E j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindex_refl (x : X.E i) : X.reindex rfl x = x := rfl
@[simp] lemma reindex_reindex (g : j = k) (h : i = j) (x : X.E i) :
    X.reindex g (X.reindex h x) = X.reindex (h.trans g) x := by subst j k; rfl
@[simp] lemma reindex_eq_zero (h : i = j) (x : X.E i) :
    X.reindex h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindex_smul [X.Scalar R] (h : i = j) (r : R) (x : X.E i) :
    X.reindex h (r • x) = r • X.reindex h x := by subst j; rfl

@[simp] lemma d_reindex (g : j+1=k) (h : i=j) (x : X.E i) :
    X.d g (X.reindex h x) = X.d (by omega) x := by subst i; rfl
@[simp] lemma reindex_d (g : j=k) (h : i+1=j) (x : X.E i) :
    X.reindex g (X.d h x) = X.d (by omega) x := by subst k; rfl
@[simp] lemma cycle_reindex (h : i=j) (x : X.E i) :
    X.Cycle (X.reindex h x) ↔ X.Cycle x := by subst i; rfl
@[simp] lemma bdry_reindex (h : i=j) (x : X.E i) :
    X.Bdry (X.reindex h x) ↔ X.Bdry x := by subst i; rfl

@[simp] lemma Hom.f_reindex (f : X ⟶ₖ Y) (h : i=j) (x : X.E i) :
    f.f j (X.reindex h x) = Y.reindex h (f.f i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindex_f (h : k=l) (g : i+j=k) (x : X.E i) (y : Y.E j) :
    Z.reindex h (p.f g x y) = p.f (by omega) x y := by subst l; rfl
@[simp] lemma f_reindex_left (h : l+j=k) (g : i=l) (x : X.E i) (y : Y.E j) :
    p.f h (X.reindex g x) y = p.f (by omega) x y := by subst i; rfl
@[simp] lemma f_reindex_right (h : i+l=k) (g : j=l) (x : X.E i) (y : Y.E j) :
    p.f h x (Y.reindex g y) = p.f (by omega) x y := by subst j; rfl
end Pairing

def reindexH (X : Cx) (h : i = j) : X.H i →+ X.H j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindexH_refl (x : X.H i) : X.reindexH rfl x = x := rfl
@[simp] lemma reindexH_reindexH (g : j = k) (h : i = j) (x : X.H i) :
    X.reindexH g (X.reindexH h x) = X.reindexH (h.trans g) x := by subst j k; rfl
@[simp] lemma reindexH_eq_zero (h : i = j) (x : X.H i) :
    X.reindexH h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindexH_smul [X.Scalar R] (h : i = j) (r : R) (x : X.H i) :
    X.reindexH h (r • x) = r • X.reindexH h x := by subst j; rfl

@[simp] lemma Hom.H_reindexH (f : X ⟶ₖ Y) (h : i=j) (x : X.H i) :
    f.H j (X.reindexH h x) = Y.reindexH h (f.H i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindexH_H (h : k=l) (g : i+j=k) (x : X.H i) (y : Y.H j) :
    Z.reindexH h (p.H g x y) = p.H (by omega) x y := by subst l; rfl
@[simp] lemma H_reindexH_left (h : l+j=k) (g : i=l) (x : X.H i) (y : Y.H j) :
    p.H h (X.reindexH g x) y = p.H (by omega) x y := by subst i; rfl
@[simp] lemma H_reindexH_right (h : i+l=k) (g : j=l) (x : X.H i) (y : Y.H j) :
    p.H h x (Y.reindexH g y) = p.H (by omega) x y := by subst j; rfl
end Pairing

/-! ## Shift -/

@[implicit_reducible] def shift (X : Cx) (n : ℤ) : Cx where
  E i := X.E (i+n)
  d h := sign n • X.d (by omega)
  d_d _ _ _ := by simp

variable {n : ℤ}

instance instScalarShift [X.Scalar R] : (X.shift n).Scalar R where
  inst i := inferInstanceAs (Module R (X.E (i+n)))
  d_smul {i j} h r x := by
    change X.E (i+n) at x
    change sign n • X.d (by omega : (i+n)+1=j+n) (r • x) = _
    rw [d_smul, smul_comm]
    rfl

namespace shift

def val : (X.shift n).E i →+ X.E (i+n) := AddMonoidHom.id _

def mk (h : i+n=j) : X.E j →+ (X.shift n).E i := X.reindex h.symm

@[simp] lemma val_mk (h : i+n=j) (x : X.E j) : val (mk h x) = X.reindex h.symm x := rfl
@[simp] lemma mk_val (x : (X.shift n).E i) : mk rfl (val x) = x := rfl

@[ext]
lemma ext {x y : (X.shift n).E i} (h : val x = val y) : x = y := h

@[simp] lemma val_smul [X.Scalar R] (r : R) (x : (X.shift n).E i) :
    val (r • x) = r • val x := rfl
@[simp] lemma mk_smul [X.Scalar R] (h : i+n=j) (r : R) (x : X.E j) :
    mk h (r • x) = r • mk h x := by subst j; rfl

@[simp] lemma val_reindex (h : i=j) (x : (X.shift n).E i) :
    val ((X.shift n).reindex h x) = X.reindex (by omega) (val x) := by subst i; rfl

@[simp] lemma val_d (h : i+1=j) (x : (X.shift n).E i) :
    val ((X.shift n).d h x) = sign n • X.d (by omega) (val x) := rfl

end shift

namespace Hom
open Cx.shift

def shift (f : X ⟶ₖ Y) (n : ℤ) : X.shift n ⟶ₖ Y.shift n where
  f i := f.f (i+n)
  comm {i j} h x := by
    change sign n • Y.d (by omega : (i+n)+1=j+n) (f.f _ x) =
      f.f _ (sign n • X.d _ x)
    rw [f.comm, map_zsmul]

@[simp] lemma val_shift (f : X ⟶ₖ Y) (x : (X.shift n).E i) :
    val ((f.shift n).f i x) = f.f _ (val x) := rfl

@[simp] lemma shift_id : (id X).shift n = id _ := rfl
@[simp] lemma shift_comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (g.comp f).shift n = (g.shift n).comp (f.shift n) := rfl
@[simp] lemma shift_zero : (0 : X ⟶ₖ Y).shift n = 0 := rfl
@[simp] lemma shift_add (f g : X ⟶ₖ Y) : (f + g).shift n = f.shift n + g.shift n := rfl

end Hom

/-! ## Shift of pairings -/

namespace Pairing
open Cx.shift

def shiftLeft (p : Pairing X Y Z) (n : ℤ) : Pairing (X.shift n) Y (Z.shift n) where
  f h := biAdd (fun x y => shift.mk rfl (p.f (by omega) (val x) y)) (by simp) (by simp)
  leibniz {i j k i' j' k'} h hi hj hk x y := by
    ext
    simp only [biAdd_apply, map_add, map_zsmul, val_d, val_mk, reindex_refl]
    rw [p.leibniz _ (by omega : (i+n)+1 = i'+n) hj, sign_add]
    simp only [smul_add, AddMonoidHom.smul_apply]
    rw [mul_comm (sign i), mul_smul, sign_smul_sign_smul]

@[simp] lemma val_shiftLeft (p : Pairing X Y Z) (h : i+j=k)
    (x : (X.shift n).E i) (y : Y.E j) :
    val ((p.shiftLeft n).f h x y) = p.f (by omega) (val x) y :=
  rfl

end Pairing

/-! ## Isomorphisms -/

section
variable {Y : Cx.{u}}

@[simp] lemma iso_hom_inv_apply (e : X ≅ Y) (x : X.E i) :
    e.inv.f i (e.hom.f i x) = x :=
  congrArg (fun f => f.f i x) e.hom_inv_id

@[simp] lemma iso_inv_hom_apply (e : X ≅ Y) (y : Y.E i) :
    e.hom.f i (e.inv.f i y) = y :=
  iso_hom_inv_apply e.symm y

end

/-! ## Canonical isos of shifts -/

open shift

def shiftZero (X : Cx) : X.shift 0 ≅ X where
  hom := {
    f i := (X.reindex (add_zero i)).comp val
    comm _ _ := by simp }
  inv := {
    f i := shift.mk (add_zero i)
    comm _ _ := by ext; simp }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp] lemma shiftZero_hom_f : X.shiftZero.hom.f i = (X.reindex (add_zero i)).comp val := rfl
@[simp] lemma shiftZero_inv_f : X.shiftZero.inv.f i = shift.mk (add_zero i) := rfl

def shiftAdd (X : Cx) {m n k : ℤ} (h : m+n=k) :
    (X.shift m).shift n ≅ X.shift k where
  hom := {
    f i := (shift.mk (by omega)).comp (val.comp val)
    comm _ _ := by ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  inv := {
    f i := (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val))
    comm _ _ := by ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable {m : ℤ}

@[simp] lemma shiftAdd_hom_f (h : m+n=k) :
    (X.shiftAdd h).hom.f i = (shift.mk (by omega)).comp (val.comp val) := rfl
@[simp] lemma shiftAdd_inv_f (h : m+n=k) :
    (X.shiftAdd h).inv.f i =
      (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val)) := rfl

@[simp] lemma linear_shiftAdd_hom [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftAdd_inv [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).inv.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_hom [X.Scalar R] :
    X.shiftZero.hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_inv [X.Scalar R] :
    X.shiftZero.inv.Linear R := by intro i r x; simp

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Exact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology LES for short exact sequences

`s : ShortExact f g`, fields inj, exact, surj. Use `s.δ` (computation via
`s.δ_cl` and `s.lift_class`), `s.naturality`, `s.les`. Also compatibility
with pairings, shifts and scalars.

`LES f g δ` in general consists of three `Function.Exact` facts.
`LES.Maps` expresses commutative squares of such sequences; `.left`,
`.mid`, `.right` transfer bijectivity via the five lemma. For example
if `s` and `s'` are short exact sequences with vertical comparison
maps `a b c` commuting with both arrows via `u v`, a quasi-isomorphism
proof for `b` follows from the analogous proofs for `a c` via
`(s.maps s' a b c u v).mid ha hc`.
-/

section
noncomputable section

universe u v w u' v' w' t
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}
  {i j k : ℤ}

/-- A short exact sequence of complexes. -/
structure ShortExact (f : X ⟶ₖ Y) (g : Y ⟶ₖ Z) : Prop where
  inj (i : ℤ) : Function.Injective (f.f i)
  exact (i : ℤ) : Function.Exact (f.f i) (g.f i)
  surj (i : ℤ) : Function.Surjective (g.f i)

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

namespace ShortExact

variable (s : ShortExact f g)
include s

lemma zero (x : X.E i) : g.f i (f.f i x) = 0 :=
  (s.exact i).apply_apply_eq_zero _

lemma comp_eq_zero : g.comp f = 0 := Hom.ext fun _ => s.zero

lemma cycle_left {x : X.E i} (hx : Y.Cycle (f.f i x)) : X.Cycle x :=
  s.inj _ (by rw [← f.comm, hx.d_zero, map_zero])

lemma lift_cycle (h : i+1=j) {z : Z.E i} (hz : Z.Cycle z) :
    ∃ y x, g.f i y = z ∧ f.f j x = Y.d h y := by
  obtain ⟨y, rfl⟩ := s.surj i z
  obtain ⟨x, hx⟩ := (s.exact j (Y.d h y)).mp (by rw [← g.comm, hz.d_zero])
  exact ⟨y,x,rfl,hx⟩

lemma cycle_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    X.Cycle x := s.cycle_left (by rw [e]; exact cycle_d ..)

lemma cycle_g_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    Z.Cycle (g.f i y) := by
  rw [cycle_iff h, g.comm, ← e, s.zero]

lemma lift_class (h : i+1=j) (a : Z.H i) :
    ∃ y x, f.f j x = Y.d h y ∧ Z.cl (g.f i y) = a := by
  obtain ⟨z,hz,rfl⟩ := cl_surj a
  obtain ⟨y,x,rfl,e⟩ := s.lift_cycle h hz
  exact ⟨y,x,e,rfl⟩

lemma bdry_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) (b : Z.Bdry (g.f i y)) : X.Bdry x := by
  obtain ⟨z, hz⟩ := b
  obtain ⟨v, rfl⟩ := s.surj _ z
  obtain ⟨u, hu⟩ := (s.exact i (y - Y.d (sub_add_cancel _ _) v)).mp
    (by rw [map_sub, ← g.comm, hz, sub_self])
  exact (bdry_iff h _).mpr ⟨u, s.inj _ (by rw [← f.comm, hu, map_sub, d_d, sub_zero, e])⟩

lemma cl_eq_of_lift (h : i+1=j) {x x' : X.E j} {y y' : Y.E i}
    (e : f.f j x = Y.d h y) (e' : f.f j x' = Y.d h y')
    (b : Z.cl (g.f i y) = Z.cl (g.f i y')) : X.cl x = X.cl x' := by
  rw [cl_eq_cl (s.cycle_of_lift h e) (s.cycle_of_lift h e')]
  apply s.bdry_of_lift h (y := y-y')
  · rw [map_sub, map_sub, e, e']
  · rw [map_sub, ← cl_eq_cl (s.cycle_g_of_lift h e) (s.cycle_g_of_lift h e')]
    exact b

lemma exists_δ (h : i+1=j) : ∃ d : Z.H i →+ X.H j,
    ∀ y x, f.f j x = Y.d h y → d (Z.cl (g.f i y)) = X.cl x := by
  choose y x e b using s.lift_class h
  refine ⟨⟨⟨fun a => X.cl (x a), ?_⟩, ?_⟩, ?_⟩
  · rw [← show X.cl (0 : X.E j) = 0 from cl_zero]
    exact s.cl_eq_of_lift h (y' := 0) (e _) (by simp) (by simp [b])
  · intro a a'
    change X.cl _ = X.cl (x a) + X.cl (x a')
    rw [← cl_add (s.cycle_of_lift h (e a)) (s.cycle_of_lift h (e a'))]
    exact s.cl_eq_of_lift h (y' := y a + y a') (e _) (by simp [e])
      (by simp [cl_add (s.cycle_g_of_lift h (e a)) (s.cycle_g_of_lift h (e a')), b])
  · exact fun _ _ h' => s.cl_eq_of_lift h (e _) h' (b _)

/-- Connecting map: lift z to y, then x is the lift of dy. -/
def δ ⦃i j : ℤ⦄ (h : i+1=j) : Z.H i →+ X.H j := (s.exists_δ h).choose

lemma δ_cl (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) :
    s.δ h (Z.cl (g.f i y)) = X.cl x :=
  (s.exists_δ h).choose_spec y x e

section
variable {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}

lemma naturality (s' : ShortExact f' g')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z')
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (h : i+1=j) (x : Z.H i) :
    s'.δ h (c.H i x) = a.H j (s.δ h x) := by
  obtain ⟨y,t,e,rfl⟩ := s.lift_class h x
  have e' : f'.f j (a.f j t) = Y'.d h (b.f i y) := by
    rw [b.comm, ← e]
    exact congrArg (fun w => w.f j t) u
  have r : g'.f i (b.f i y) = c.f i (g.f i y) :=
    congrArg (fun w => w.f i y) v
  rw [s.δ_cl h e, a.H_cl (s.cycle_of_lift h e), c.H_cl (s.cycle_g_of_lift h e),
    ← r, s'.δ_cl h e']

end

section
variable {R : Type*} [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma δ_smul (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (r : R) (a : Z.H i) :
    s.δ h (r • a) = r • s.δ h a :=
  s.naturality s (X.smulMap r) (Y.smulMap r) (Z.smulMap r)
    (Hom.ext fun i => hf i r) (Hom.ext fun i => hg i r) h a

def δLinear (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) :
    Z.H i →ₗ[R] X.H j where
  __ := s.δ h
  map_smul' := s.δ_smul hf hg h

@[simp] lemma δLinear_apply (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (x : Z.H i) :
    s.δLinear hf hg h x = s.δ h x := rfl

end

end ShortExact

end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Fiber
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Homotopy and fiber

* `Homotopy f g`: sd + ds = f - g.
* `fiber f`: degree i is X^i × Y^(i-1), d(x,y)=(dx,fx-dy).
* `fiber.π`, `fiber.ι`: maps in
  0 → Y[-1] → fiber → X → 0.
* `fiber.δ` has sign minus: y ↦ (0,-y). The LES
  `fiber.les`: ... H fiber → H X → H Y → H fiber ...
  is therefore compatible with the short exact sequence LES for
  an exact sequence 0 → W → X → Y → 0 via the natural quasi-iso
  `ShortExact.toFiber` from W to fiber.
* For a scalar `R`, the fiber has a scalar structure when f is linear.
  Use `letI : Fact (f.Linear R) := ⟨...⟩` to activate.
* `fiber.lift` maps to a fiber given a nullhomotopy.
  `fiber.map` between fibers from a commutative square.
  `fiber.pairingLeft`, `fiber.pairingRight` take compatible pairings
  to pairings on fibers in the target and in one slot.

Use `fiber.fst`, `fiber.snd`, `fiber.mk`. Often `ext <;> simp` works.
For some goals involving reindex try `simp [← Hom.comm]` to normalize
d after maps (thus absorbing reindex).
-/

section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

-- Further reindexing normalization.

@[simp] lemma prod.fst_reindex (h : i=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma prod.snd_reindex (h : i=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).reindex h x) = Y.reindex h (snd x) := by subst j; rfl
@[simp] lemma pi.eval_reindex {ι : Type*} {X : ι → Cx} (h : i=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).reindex h x) = (X a).reindex h (eval a x) := by subst j; rfl
@[simp] lemma single.val_reindex {A : Type*} [AddCommGroup A]
    (h : i=j) (x : (single k A).E i) : val ((single k A).reindex h x) = val x := by
  subst j; rfl

/-! ## Homotopy -/

/-- A cochain homotopy: sd + ds = f - g. -/
structure Homotopy (f g : X ⟶ₖ Y) where
  s (i : ℤ) : X.E i →+ Y.E (i-1)
  s_d {i j : ℤ} (h : i+1=j) (x : X.E i) :
    s j (X.d h x) = Y.reindex (by omega) (f.f i x - g.f i x) - Y.d (by omega) (s i x)

namespace Homotopy
variable {f g t : X ⟶ₖ Y}

@[ext]
lemma ext {H K : Homotopy f g} (h : ∀ i x, H.s i x = K.s i x) : H = K := by
  cases H; cases K; congr
  exact funext fun i => AddMonoidHom.ext (h i)

@[simp] lemma s_reindex (H : Homotopy f g) (h : i=j) (x : X.E i) :
    H.s j (X.reindex h x) = Y.reindex (by omega) (H.s i x) := by subst j; rfl

def ofEq (h : f = g) : Homotopy f g where
  s _ := 0
  s_d _ _ := by simp [h]

@[simp] lemma ofEq_s (h : f = g) : (ofEq h).s i = 0 := rfl

def symm (H : Homotopy f g) : Homotopy g f where
  s i := -H.s i
  s_d _ _ := by simp [H.s_d]; abel

@[simp] lemma symm_s (H : Homotopy f g) : H.symm.s i = -H.s i := rfl

def trans (H : Homotopy f g) (K : Homotopy g t) : Homotopy f t where
  s i := H.s i + K.s i
  s_d _ _ := by simp [H.s_d, K.s_d]; abel

@[simp] lemma trans_s (H : Homotopy f g) (K : Homotopy g t) :
    (H.trans K).s i = H.s i + K.s i := rfl

def pre (H : Homotopy f g) (a : Z ⟶ₖ X) : Homotopy (f.comp a) (g.comp a) where
  s i := (H.s i).comp (a.f i)
  s_d _ _ := by
    simp only [AddMonoidHom.comp_apply, Hom.comp_f]
    rw [← a.comm, H.s_d]

def post (H : Homotopy f g) (b : Y ⟶ₖ Z) : Homotopy (b.comp f) (b.comp g) where
  s i := (b.f _).comp (H.s i)
  s_d _ _ := by simp [H.s_d]

@[simp] lemma pre_s (H : Homotopy f g) (a : Z ⟶ₖ X) :
    (H.pre a).s i = (H.s i).comp (a.f i) := rfl
@[simp] lemma post_s (H : Homotopy f g) (b : Y ⟶ₖ Z) :
    (H.post b).s i = (b.f _).comp (H.s i) := rfl

end Homotopy

/-! ## Fiber of a map -/

/-- Cochain fiber. Differential: (dx, fx - dy). -/
@[implicit_reducible]
def fiber (f : X ⟶ₖ Y) : Cx where
  E i := .of (X.E i × Y.E (i-1))
  d {i j} h := {
    toFun := fun ((x,y) : X.E i × Y.E (i-1)) => (X.d h x, Y.reindex (by omega) (f.f i x) - Y.d (by omega) y)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  d_d _ _ _ := by ext <;> simp [← Hom.comm]

namespace fiber

variable {f : X ⟶ₖ Y}

def fst : (fiber f).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (fiber f).E i →+ Y.E (i-1) := AddMonoidHom.snd _ _

def mk (x : X.E i) (y : Y.E (i-1)) : (fiber f).E i := (x,y)
@[simp] lemma fst_mk (x : X.E i) (y : Y.E (i-1)) : fst (mk (f := f) x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E (i-1)) : snd (mk (f := f) x y) = y := rfl
@[simp] lemma mk_eta (x : (fiber f).E i) : mk (fst x) (snd x) = x := rfl

@[ext] lemma ext {x y : (fiber f).E i} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

@[simp] lemma fst_d (h : i+1=j) (x : (fiber f).E i) :
    fst ((fiber f).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (fiber f).E i) :
    snd ((fiber f).d h x) = Y.reindex (by omega) (f.f i (fst x)) - Y.d (by omega) (snd x) := rfl

@[simp] lemma fst_reindex (h : i=j) (x : (fiber f).E i) :
    fst ((fiber f).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma snd_reindex (h : i=j) (x : (fiber f).E i) :
    snd ((fiber f).reindex h x) = Y.reindex (by omega) (snd x) := by subst j; rfl

section
variable [X.Scalar R] [Y.Scalar R] [hf : Fact (f.Linear R)]

instance instScalar : (fiber f).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E (i-1)))
  d_smul {i j} h r x := by
    apply Prod.ext
    · exact d_smul ..
    · change Y.reindex _ (f.f i (r • fst x)) - Y.d _ (r • snd x) = r • snd ((fiber f).d h x)
      rw [hf.out, d_smul, reindex_smul, ← smul_sub]
      rfl

@[simp] lemma fst_smul (r : R) (x : (fiber f).E i) : fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul (r : R) (x : (fiber f).E i) : snd (r • x) = r • snd x := rfl

end

def π (f : X ⟶ₖ Y) : fiber f ⟶ₖ X where
  f _ := fst
  comm _ _ := rfl

@[simp] lemma π_f : (π f).f i = fst := rfl

@[simp] lemma cycle_fst {x : (fiber f).E i} (hx : (fiber f).Cycle x) : X.Cycle (fst x) :=
  hx.map (π f)

def homotopy (f : X ⟶ₖ Y) : Homotopy (f.comp (π f)) 0 where
  s _ := snd
  s_d _ _ := by simp

@[simp] lemma homotopy_s : (homotopy f).s i = snd := rfl

/-- Universal map from a map and a nullhomotopy. -/
def lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) : Z ⟶ₖ fiber f where
  f i := (a.f i).prod (H.s i)
  comm h x := by
    change (fiber f).d h (mk (a.f _ x) (H.s _ x)) = mk _ _
    ext <;> simp [H.s_d]

@[simp] lemma fst_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    fst ((lift a H).f i z) = a.f i z := rfl
@[simp] lemma snd_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    snd ((lift a H).f i z) = H.s i z := rfl
@[simp] lemma π_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) :
    (π f).comp (lift a H) = a := rfl

def ι (f : X ⟶ₖ Y) : Y.shift (-1) ⟶ₖ fiber f where
  f _ := (0 : _ →+ _).prod ((Y.reindex (by omega)).comp shift.val)
  comm h x := by
    change (fiber f).d h (mk 0 (Y.reindex (by omega) (shift.val x))) =
      mk 0 (Y.reindex (by omega) (shift.val ((Y.shift (-1)).d h x)))
    ext <;> simp

@[simp] lemma ι_f_apply (y : (Y.shift (-1)).E i) :
    (ι f).f i y = mk 0 (Y.reindex (by omega) (shift.val y)) := rfl
@[simp] lemma π_ι : (π f).comp (ι f) = 0 := rfl

section
variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

@[simp] lemma linear_π : (π f).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_ι : (ι f).Linear R := by intro i r x; ext <;> simp

end

/-! ## Fiber maps -/

variable {g : X' ⟶ₖ Y'}

/-- Map induced by a commutative square. -/
def map (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    fiber f ⟶ₖ fiber g where
  f i := (a.f i).prodMap (b.f (i-1))
  comm h x := by
    change (fiber g).d h (mk (a.f _ (fst x)) (b.f _ (snd x))) =
      mk (a.f _ (fst _)) (b.f _ (snd _))
    ext
    · simp
    · have e := congrArg (fun t => t.f _ (fst x)) w
      simp at e
      simp [e]

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)

@[simp] lemma fst_map (x : (fiber f).E i) :
    fst ((map a b w).f i x) = a.f i (fst x) := rfl
@[simp] lemma snd_map (x : (fiber f).E i) :
    snd ((map a b w).f i x) = b.f _ (snd x) := rfl

@[simp] lemma π_map : (π g).comp (map a b w) = a.comp (π f) := rfl
@[simp] lemma map_ι : (map a b w).comp (ι f) = (ι g).comp (b.shift _) := by
  ext <;> first | rfl | simp

end

@[simp] lemma map_id : map (f := f) (g := f) (Hom.id _) (Hom.id _) rfl = Hom.id _ := rfl

/-! ## Fiber sequence -/

end fiber

namespace ShortExact
open fiber
variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

/-- Comparison to the fiber. -/
def toFiber (s : ShortExact f g) : X ⟶ₖ fiber g :=
  lift f (Homotopy.ofEq s.comp_eq_zero)

@[simp] lemma toFiber_f_apply (s : ShortExact f g) (x : X.E i) :
    s.toFiber.f i x = fiber.mk (f.f i x) 0 := rfl

@[simp] lemma π_toFiber (s : ShortExact f g) : (π g).comp s.toFiber = f := rfl

end ShortExact

/-! ## One-sided pairings -/

namespace fiber

variable {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}

/-- Given pairings compatible with arrows on the first input and output,
pair on fibers in those slots. -/
def pairingLeft (p : Pairing X Z X') (q : Pairing Y Z Y')
    (m : p.Maps q f (Hom.id Z) g) : Pairing (fiber f) Z (fiber g) where
  f h := biAdd
    (fun x z => mk (p.f h (fst x) z) (q.f (by omega) (snd x) z))
    (by intros; ext <;> simp) (by intros; ext <;> simp)
  leibniz {i j k i' j' k'} h hi hj hk x z := by
    ext
    · simp; rw [p.leibniz h hi hj]
    · simp
      rw [q.leibniz _ (by omega : i-1+1=i'-1) hj, m, sign_sub_one]
      simp
      abel

section
variable (p : Pairing X Z X') (q : Pairing Y Z Y') (m : p.Maps q f (Hom.id Z) g)

@[simp] lemma fst_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    fst ((pairingLeft p q m).f h x z) = p.f h (fst x) z := rfl

@[simp] lemma snd_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    snd ((pairingLeft p q m).f h x z) = q.f (by omega) (snd x) z := rfl

end

end fiber
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_SemiBase
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semicosimplicial combinatorics

* Generators `δ i` and relations for `SemiSimplexCategory`: `Semi.ofFaces`.
* `Semi.front`, `Semi.back`, `Semi.alt`, Leibniz identity `Semi.alt_aw`.
-/

section
noncomputable section

open Simplicial SemiSimplexCategory CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Semi

variable {a b c m n p q : ℕ}

/-- Inclusion into simplex category, with definitional objects. -/
def incl (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : ⦋m⦌ ⟶ ⦋n⦌ := toSimplexCategory.map f

@[simp] lemma incl_id : incl (𝟙 ⦋n⦌ₛ) = 𝟙 _ := toSimplexCategory.map_id _
@[simp] lemma incl_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    incl (f ≫ g) = incl f ≫ incl g := toSimplexCategory.map_comp f g

lemma incl_injective : Function.Injective (@incl m n) := toSimplexCategory.map_injective
instance instMonoSimplexCategoryIncl (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : Mono (incl f) :=
  (inferInstance : Mono (toSimplexCategory.map f))

@[simp] lemma len_mk (n : ℕ) : ⦋n⦌ₛ.len = n := rfl

lemma le_of_hom (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : m ≤ n := SimplexCategory.le_of_mono (incl f)
lemma end_eq (f : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : f = 𝟙 _ :=
  incl_injective (by rw [incl_id, SimplexCategory.eq_id_of_mono (incl f)])

def ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  @homOfMono _ _ f hf

@[simp] lemma incl_ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] :
    incl (ofMono f) = f := @toSimplexCategory_map_homOfMono _ _ f hf

/-- The coface omitting i. -/
def δ (i : Fin (n+2)) : ⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ :=
  ofMono (SimplexCategory.δ i)

@[simp] lemma incl_δ (i : Fin (n+2)) : incl (δ i) = SimplexCategory.δ i :=
  incl_ofMono _

@[simp] lemma homEquiv_δ (i : Fin (n+2)) (j : Fin (n+1)) :
    homEquiv (δ i) j = i.succAbove j := by
  exact ConcreteCategory.congr_hom (incl_δ i) j

lemma δ_comp_δ {i j : Fin (n+2)} (h : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc :=
  incl_injective (by simp [SimplexCategory.δ_comp_δ h])

lemma factor_of_miss (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (i : Fin (n+2))
    (h : ∀ x, homEquiv f x ≠ i) :
    ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (incl f) i h
  have : Mono (g ≫ SimplexCategory.δ i) := hg ▸ inferInstanceAs (Mono (incl f))
  have := mono_of_mono g (SimplexCategory.δ i)
  exact ⟨ofMono g, incl_injective (by simp [hg])⟩

lemma factor_δ (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ i, ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  have hn : ¬Function.Surjective (homEquiv f) := by
    intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp at this
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i, factor_of_miss f i (fun x e => hi ⟨x,e⟩)⟩

/-- Induction on the target simplex. -/
lemma hom_induction {m : ℕ} {P : ∀ {n}, (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → Prop}
    (hid : P (𝟙 _))
    (step : ∀ {n} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) i, P f → P (f ≫ δ i))
    (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : P f := by
  have h := le_of_hom f
  induction n, h using Nat.le_induction with
  | base => rw [end_eq f]; exact hid
  | succ n h ih =>
    obtain ⟨i,g,rfl⟩ := factor_δ f (by omega)
    exact step _ _ (ih g)

lemma diamond {i j : Fin (n+2)} (h : i ≤ j) {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ}
    (e : f ≫ δ j.succ = g ≫ δ i.castSucc) :
    ∃ k, f = k ≫ δ i ∧ g = k ≫ δ j := by
  have hm (x) : homEquiv f x ≠ i := by
    intro he
    have eq := congrArg (fun a => homEquiv a x) e
    simp [he, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)] at eq
  obtain ⟨k,rfl⟩ := factor_of_miss f i hm
  rw [Category.assoc, δ_comp_δ h, ← Category.assoc, cancel_mono] at e
  exact ⟨k,rfl,e.symm⟩

lemma δ_injective : Function.Injective (@δ n) :=
  fun _ _ e => SimplexCategory.δ_injective (by simpa using congrArg incl e)

/-! ## Constructing semicosimplicial objects -/

variable {C : Type*} [Category* C]

namespace Build

variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))

def eval : {n : ℕ} → (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → (X m ⟶ X n)
  | 0, f => eqToHom (congrArg X (Nat.eq_zero_of_le_zero (le_of_hom f)))
  | n+1, f =>
    if h : m = n+1 then eqToHom (congrArg X h)
    else
      let e := factor_δ f ((le_of_hom f).lt_of_ne h)
      eval e.choose_spec.choose ≫ d e.choose

lemma eval_id : eval X d (𝟙 ⦋m⦌ₛ) = 𝟙 _ := by cases m <;> simp [eval]

lemma eval_factor (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ g i, f = g ≫ δ i ∧ eval X d f = eval X d g ≫ d i := by
  rw [eval, dite_eq_right h.ne]
  exact ⟨_, _, (factor_δ f h).choose_spec.choose_spec, rfl⟩

variable (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j →
    d i ≫ d j.succ = d j ≫ d i.castSucc)
include rel

lemma eval_step (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (i : Fin (n+2)) :
    eval X d (f ≫ δ i) = eval X d f ≫ d i := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero (le_of_hom f)
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) (by decide)
    rw [h]
    rw [end_eq f, end_eq g] at e ⊢
    simp only [Category.id_comp] at e
    rw [δ_injective e]
  | succ n ih =>
    have cmp {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ} {i j : Fin (n+3)}
        (h : j < i) (e : f ≫ δ i = g ≫ δ j) :
        eval X d f ≫ d i = eval X d g ≫ d j := by
      cases i using Fin.cases
      · exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
      case succ i =>
        cases j using Fin.lastCases
        · exact False.elim (not_lt_of_ge (Fin.le_last _) h)
        case cast j =>
          have hij := Fin.castSucc_lt_succ_iff.mp h
          obtain ⟨k,rfl,rfl⟩ := diamond hij e
          rw [ih, ih, Category.assoc, Category.assoc, rel hij]
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) ((le_of_hom f).trans_lt (Nat.lt_succ_self _))
    rw [h]
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact cmp hij e.symm
    · rw [(cancel_mono _).mp e]
    · exact (cmp hij e).symm

lemma eval_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    eval X d (f ≫ g) = eval X d f ≫ eval X d g := by
  induction g using hom_induction with
  | hid => simp [eval_id]
  | step g i ih => rw [← Category.assoc, eval_step X d rel, eval_step X d rel, ih, Category.assoc]

end Build

section
variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))
  (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc)

/-- Make a semicosimplicial object from cofaces and the coface relations. -/
@[implicit_reducible] def ofFaces
    (hr : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc) :
    SemiSimplexCategory ⥤ C where
  obj a := X a.len
  map f := Build.eval X d f
  map_id _ := Build.eval_id ..
  map_comp f g := Build.eval_comp X d hr f g

@[simp] lemma ofFaces_obj (n : ℕ) : (ofFaces X d rel).obj ⦋n⦌ₛ = X n := rfl

@[simp] lemma ofFaces_map_δ (i : Fin (n+2)) : (ofFaces X d rel).map (δ i) = d i := by
  change Build.eval X d (δ i) = d i
  simpa [Build.eval_id] using Build.eval_step X d rel (𝟙 _) i

end

section
variable {X Y : SemiSimplexCategory ⥤ C}

def mkNatTrans (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ)
    (nat : ∀ {n} i, X.map (δ i) ≫ app (n+1) = app n ≫ Y.map (δ i)) :
    X ⟶ Y where
  app a := app a.len
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ f
    change X.map f ≫ app n = app m ≫ Y.map f
    induction f using hom_induction with
    | hid => simp
    | step f i ih => rw [X.map_comp, Category.assoc, nat, ← Category.assoc, ih, Y.map_comp,
                         Category.assoc]

@[simp] lemma mkNatTrans_app (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ) (nat) (n : ℕ) :
    (mkNatTrans app nat).app ⦋n⦌ₛ = app n := rfl

end

/-! ## Vertices, fronts, backs -/

/-! ## Alternating sums -/

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def alt (f : Fin n → A) : A := ∑ i, sign i.val • f i

@[simp] lemma map_alt {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (g : F) (f : Fin n → A) : g (alt f) = alt fun i => g (f i) := by simp [alt]

@[simp] lemma alt_apply (f : Fin n → A →+ B) (x : A) :
    (alt f : A →+ B) x = alt (fun i => f i x) := map_alt (AddMonoidHom.eval x) f

@[simp] lemma alt_nil (f : Fin 0 → A) : alt f = 0 := by simp [alt]

lemma alt_succ (f : Fin (n+1) → A) :
    alt f = f 0 - alt (fun i => f i.succ) := by
  rw [alt, Fin.sum_univ_succ]
  simp [alt, sub_eq_add_neg]

@[simp] lemma alt_zero : alt (fun _ : Fin n => (0 : A)) = 0 := by simp [alt]

lemma alt_sub (f g : Fin n → A) :
    alt (fun i => f i - g i) = alt f - alt g := by simp [alt, smul_sub, Finset.sum_sub_distrib]

-- Same induction as Betti.altSum_altSum (Geo/Betti/Basic);
-- reproduced with our sign, avoiding topology dependencies here.
lemma alt_alt (f : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f j.succ i = f i.castSucc j) :
    alt (fun i => alt (f i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alt_succ]
    have e : (fun i : Fin (n + 1) => alt (f i.succ)) =
        fun i => f 0 i - alt (fun j => f i.succ j.succ) := by
      funext i
      rw [alt_succ, h 0 i (Fin.zero_le i)]
      rfl
    rw [e, alt_sub, ih (fun i j => f i.succ j.succ), sub_zero, sub_self]
    intro i j hij
    exact h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)

end OAI.NumberTheory.Transcendence.Cx.Semi
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Cx_Tower
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

lemma Hom.congr_f {X : Cx} {Y : Cx} {f g : X ⟶ₖ Y} (h : f = g) {i : ℤ} (x : X.E i) :
    f.f i x = g.f i x := by rw [h]

/-- A complex of complexes, in nonnegative horizontal degrees. -/
structure Tower (X : ℕ → Cx.{u}) where
  d (p : ℕ) : X p ⟶ₖ X (p+1)
  d_d (p : ℕ) : (d (p+1)).comp (d p) = 0

attribute [simp] Tower.d_d

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

@[simp] lemma d_d_f (T : Tower X) (p : ℕ) (x : (X p).E i) :
    (T.d (p+1)).f i ((T.d p).f i x) = 0 := Hom.congr_f (T.d_d p) x

structure Hom (T : Tower X) (U : Tower Y) where
  app (p : ℕ) : X p ⟶ₖ Y p
  comm (p : ℕ) : (U.d p).comp (app p) = (app (p+1)).comp (T.d p)

class IsLinear (T : Tower X) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] : Prop where
  linear (p : ℕ) : (T.d p).Linear R

@[simp] lemma linear_d (T : Tower X) [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) : (T.d p).Linear R :=
  IsLinear.linear p

@[simp] lemma d_f_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).E i) :
    (T.d p).f i (r • x) = r • (T.d p).f i x := linear_d ..

namespace Hom

@[simp] lemma comm_f (f : T.Hom U) (p : ℕ) (x : (X p).E i) :
    (U.d p).f i ((f.app p).f i x) = (f.app (p+1)).f i ((T.d p).f i x) :=
  Cx.Hom.congr_f (f.comm p) x

def id (T : Tower X) : Hom T T where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom U V) (α : Hom T U) : Hom T V where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id T).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom U V) (α : Hom T U) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom T U) : (id U).comp α = α := rfl
@[simp] lemma comp_id (α : Hom T U) : α.comp (id T) = α := rfl

instance instZero : Zero (Hom T U) := ⟨⟨0, by simp⟩⟩
instance instAdd : Add (Hom T U) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp⟩⟩
instance instNeg : Neg (Hom T U) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp⟩⟩
instance instSub : Sub (Hom T U) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp⟩⟩
instance instSMulNat : SMul ℕ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩
instance instSMulInt : SMul ℤ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩

@[simp] lemma zero_app (p : ℕ) : (0 : Hom T U).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom T U) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom T U) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom T U) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl

end Hom

/-! ## Total -/

/-- Vertical degree. Kept as `vdeg` to shield the dependent occurrences
from definitional simplification (cast through addition). -/
abbrev vdeg (i : ℤ) (p : ℕ) : ℤ := i - p


abbrev Entries (_ : Tower X) (i : ℤ) := ∀ p : ℕ, (X p).E (vdeg i p)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def horAux (T : Tower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  AddMonoidHom.pi fun
    | 0 => 0
    | p+1 => ((X (p+1)).reindex (by 
                                      exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (@id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i p) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg j (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool
    (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@Option.none Int)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 2) (@instOfNat (nat_lit 2)))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0)
    (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible
    (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i
    (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.combo_sat' (Lean.Omega.Constraint.mk (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@Option.some Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))) (@Option.none Int)) (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Constraint.addEquality_sat (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) j) (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@Eq.symm Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@id (@Eq Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))))) (@Int.sub_eq_zero_of_eq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) j h))) (@Lean.Omega.Constraint.addInequality_sat (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt p)) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j
    (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) j (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))
    (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.sub_congr j (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) j (@Lean.Omega.LinearCombo.coordinate_eval_1 i j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Nat.cast Int instNatCastInt p)
    (@Lean.Omega.LinearCombo.coordinate_eval_2 i j (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))
    (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0)
    (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int j (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))))))).comp <|
        ((T.d p).f _).comp (Pi.evalAddMonoidHom _ p)

@[simp] lemma horAux_zero (h : i+1=j) (x : T.Entries i) : T.horAux h x 0 = 0 := rfl

/-! ## Mapping -/

/-! ## Edge -/

/-! ## Fiber -/

end Tower
end OAI.NumberTheory.Transcendence.Cx
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Deligne_Excise
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Excision pairs and valuation points -/
section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z X' Y' Z' : Scheme.{u}}
variable {i : Z ⟶ X} {f : Y ⟶ X}
variable {V : Type u} [CommRing V]

section Val

variable [IsDomain V] [ValuationRing V]

lemma Scheme.Hom.existsUnique_val (f : Y ⟶ X) [hf : IsProper f]
    {K : Type u} [Field K] [Algebra V K] [IsFractionRing V K]
    (x : X.pt V) (y : Y.pt K) (e : f.pt y = x.map (algebraMap V K)) :
    ∃! z, f.pt z = x ∧ z.map (algebraMap V K) = y := by
  let s : ValuativeCommSq f := { R := V, K := K, i₁ := y.hom, i₂ := x.hom,
                                  commSq := ⟨congrArg pt.hom e⟩ }
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨u⟩ := hf.1.1.1 s
  let d : s.commSq.LiftStruct := u.default
  exact ⟨⟨d.l⟩, ⟨pt.ext d.fac_right, pt.ext d.fac_left⟩, fun z h =>
    pt.ext <| congrArg CommSq.LiftStruct.l <| u.uniq
      ⟨z.hom, congrArg pt.hom h.2, congrArg pt.hom h.1⟩⟩

end Val

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_Residue
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residue points

Notation close to `Point.Local`, adapted to field-valued points.
`X.ptRes x` is the canonical point with values in `X.residueField x`.
`a.evalRes` is the map on residue fields for a field-valued point.

Also the `Sp` bridges: `Sp.osEquiv`, `Sp.resEquiv` for stalks and
residue fields of affines, compatible with `.ptOs` and `.ptRes`.
And field-of-definition criteria, including for pullbacks.

As with maps on stalks, when specifying the point in a dependent
expression such as the domain of `evalRes`, try the primed version
to avoid depending on defeq at non-default transparency.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

open Scheme.pt

namespace Sp

local instance instIsPrimeCarrierOfAsIdeal (x : Sp R) : (x.asIdeal : Ideal R).IsPrime := x.isPrime

/-- Standard identification of the residue field. -/
def resEquiv (x : Sp R) : (Sp R).residueField x ≃+* x.asIdeal.ResidueField :=
  (Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimension and transcendence degree for schemes

`Order.height x` is dimension of the closure, `Order.coheight x`
dimension of stalk; both in ℕ∞. `topologicalKrullDim X = Order.krullDim X`,
supremum of heights or coheights in `WithBot ℕ∞`.

For schemes locally of finite type over a field:

* height equals residual transcendence degree;
* height plus codimension in any larger irreducible subset
  equals height of that subset;
* finite dimension if quasi-compact.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

lemma topologicalKrullDim_sp (A : Type u) [CommRing A] :
    topologicalKrullDim (Sp A) = ringKrullDim A :=
  (Scheme.topologicalKrullDim_eq _).trans
    ((Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _)).trans
      Order.krullDim_orderDual)

namespace Sp

set_option backward.isDefEq.respectTransparency false in
lemma height_eq_ringKrullDim (x : Sp A) :
    (Order.height x : WithBot ℕ∞) = ringKrullDim (A ⧸ x.asIdeal) := by
  let i := map (Ideal.Quotient.mk x.asIdeal)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let η : Sp (A ⧸ x.asIdeal) := ⟨⊥, inferInstance⟩
  have e : i η = x := PrimeSpectrum.ext (Ideal.mk_ker)
  rw [← topologicalKrullDim_sp, Scheme.dim_eq_height (x := η) (fun y =>
      (specOrderIsoPrimeSpectrum _).le_iff_le.mp (show ⊥ ≤ y.asIdeal from bot_le)),
    ← i.height_of_isClosedImmersion, e]

end Sp

namespace Scheme.Hom

lemma through_affine (x : X) :
    ∃ (A : CommRingCat.{u}) (i : Sp A ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i := by
  obtain ⟨j,y,rfl⟩ := X.affineCover.exists_eq x
  exact ⟨_, X.affineCover.f j, inferInstanceAs (IsOpenImmersion (X.affineCover.f j)), y, rfl⟩

end Scheme.Hom

open Scheme.IdealSheafData TopologicalSpace

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Decompose
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

lemma isCartier_prod {s : Finset ι} (h : ∀ i ∈ s, (D i).IsCartier) :
    (∏ i ∈ s, D i).IsCartier := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isCartier_top
  | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Dense
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Density of Cartier complements -/

section

open Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}} {x : X} {s t : X.Raw}

open IdealSheafData

lemma IdealSheafData.QCAt.exists_pow_mul_mem {I : IdealFamily X} (h : QCAt x I)
    (hs : X.RegAt x s) (ht : X.RegAt x t)
    (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y ∈ I y) :
    ∃ n : ℕ, s x ^ n * t x ∈ I x := by
  obtain ⟨U, hx, hu⟩ := IdealSheafData.exists_affine_nhds
    (he.and (h.eventually.and (hs.eventually.and ht.eventually)))
  have rs : X.RegOn (U.1 : Set X) s := fun y hy ↦ (hu y hy).2.2.1
  have rt : X.RegOn (U.1 : Set X) t := fun y hy ↦ (hu y hy).2.2.2
  obtain ⟨n, hn⟩ := exists_power_mem_sections U.2.isCompact
    (fun y hy ↦ (hu y hy).2.1) rt.sectionOf rs.sectionOf (fun y hy ↦ by
      rw [rs.germOs_sectionOf, rt.germOs_sectionOf]
      exact (hu y hy).1)
  have := mem_sections.mp hn x hx
  rw [map_mul, map_pow, rs.germOs_sectionOf, rt.germOs_sectionOf] at this
  exact ⟨n, this⟩

lemma RegAt.exists_pow_mul_eq_zero (hs : X.RegAt x s) (ht : X.RegAt x t)
    (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y = 0) :
    ∃ n : ℕ, s x ^ n * t x = 0 := by
  obtain ⟨n, hn⟩ := ((⊥ : X.IdealSheafData).qcAt_stalk x).exists_pow_mul_mem hs ht
    (he.mono fun _ h hy ↦ by simp [h hy])
  exact ⟨n, by simpa using hn⟩

lemma RegAt.eq_zero_of_eventually (hs : X.RegAt x s) (ht : X.RegAt x t)
    (h : s x ∈ (X.Os x)⁰) (he : ∀ᶠ y in 𝓝 x, IsUnit (s y) → t y = 0) :
    t x = 0 := by
  obtain ⟨n, hn⟩ := hs.exists_pow_mul_eq_zero ht he
  exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem h n)).mp (by rw [hn, mul_zero])

namespace IdealSheafData

variable {I : X.IdealSheafData}

lemma eq_zero_of_eventually {a : X.Os x} (ha : a ∈ (X.Os x)⁰) (hm : a ∈ I.stalk x)
    (ht : X.RegAt x t) (he : ∀ᶠ y in 𝓝 x, y ∉ I.support → t y = 0) :
    t x = 0 := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  apply hs.eq_zero_of_eventually ht ha
  filter_upwards [I.eventually_mem_stalk hs hm, he] with y hy ey unit
  exact ey (fun h ↦ (I.mem_support_iff_stalk_le.mp h hy) unit)

lemma mem_closure_compl {a : X.Os x} (ha : a ∈ (X.Os x)⁰) (hm : a ∈ I.stalk x) :
    x ∈ closure (I.support.compl : Set X) :=
  mem_closure_iff_frequently.mpr fun hn ↦
    one_ne_zero (eq_zero_of_eventually ha hm (X.regAt_one _)
      (hn.mono fun _ nh hy ↦ (nh hy).elim))

lemma IsCartier.dense_compl (h : I.IsCartier) :
    Dense (I.support.compl : Set X) := by
  intro x
  obtain ⟨a, ha, eq⟩ := h.exists_stalk x
  exact mem_closure_compl ha (by rw [eq]; exact Ideal.mem_span_singleton_self a)

end IdealSheafData
end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Ideal_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideals of scheme-theoretic images

Stalks on the image, for quasi-compact maps inducing
the topology. Also restriction of kernel to an open.
-/

section
noncomputable section

open CategoryTheory Limits Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y)

lemma stalk_map_le (x : X) :
    (I.map f).stalk (f x) ≤ (I.stalk x).comap (f.mapOs x) := by
  rw [← Ideal.map_le_iff_le_comap, ← stalk_comap]
  exact stalk_mono (I.comap_map_le f) x

variable [QuasiCompact f]

lemma mem_stalk_map_iff {y : Y} {s : Y.Raw} (hs : Y.RegAt y s) :
    s y ∈ (I.map f).stalk y ↔
      ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x ∈ I.stalk x := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ (I.map f).stalk z}, (I.map f).eventually_mem_stalk hs h,
      fun x hx => I.stalk_map_le f x hx⟩
  · rintro ⟨V,hV,h⟩
    apply ((I.subschemeι ≫ f).mem_stalk_ker_iff hs).mpr
    refine ⟨V,hV,fun x hx => ?_⟩
    change (I.subschemeι ≫ f).rawMap s x = 0
    rw [Hom.comp_rawMap, RingHom.comp_apply, Hom.rawMap_apply,
      ← RingHom.mem_ker, ker_mapOs_subschemeι]
    exact @h (I.subschemeι x) hx

lemma stalk_map_of_isInducing (hf : IsInducing f) (x : X) :
    (I.map f).stalk (f x) = (I.stalk x).comap (f.mapOs x) := by
  refine le_antisymm (I.stalk_map_le f x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [mem_stalk_map_iff _ _ hs, ← hf.nhds_eq_comap]
  exact I.eventually_mem_stalk (hs.map f x) ha

lemma stalk_map [IsPreimmersion f] (x : X) :
    (I.map f).stalk (f x) = (I.stalk x).comap (f.mapOs x) :=
  I.stalk_map_of_isInducing f f.isEmbedding.isInducing x

lemma comap_map [IsPreimmersion f] : (I.map f).comap f = I := by
  apply ext_stalk
  intro x
  rw [stalk_comap, stalk_map]
  exact Ideal.map_comap_of_surjective _ (f.stalkMap_surjective x) _

end AlgebraicGeometry.Scheme.IdealSheafData
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Forms
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# De Rham complex

For `D : Diff P` this constructs the differential on the exterior algebra of
`D.Omega` extending `D.dx` and killing `D.dlog`.

* `D.cdga : CDGA`
* Total ring `D.Forms`; generators `D.of`, `D.Dx`, `D.Dlog`.
* Degree 0 and 1 generators `D.base`, `D.dx₁`, `D.dlog₁`.
* Functoriality: `Allows.map`.
* Universal property maps to other CDGAs: `IsMap.lift`, `hom_ext`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff
open GA

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-! ## Building the differential -/

def jet : Jet A D.rawGA where
  base := (Exterior.base _ _).toRingHom
  δ := D.delta
  δ_mul := D.deriv0.mul

end OAI.NumberTheory.Transcendence.Diff
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.const_additive _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance

end ModSh

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

end ModSh.Hom

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Geom.pull_additive _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Core API. Generation from a basis; chart and constant sheaves;
sections are maps from chart sheaves; abelian group structure. -/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : S.Obj}

def Sh.const (S : Site) (X : Type*) : Sh S := ⟨_, Sheets.const S X⟩

namespace Sheets

def evalAdd (a : Sheets A) [∀ p, AddCommGroup (B p)] (b : Sheets B) [b.Additive]
    (p : S.pt) (x : A p) : a.Hom b →+ B p where
  toFun f := f p x
  map_zero' := rfl
  map_add' _ _ := rfl

end Sheets

namespace AbSh

abbrev Sec (A : AbSh S) (U : S.Obj) := A.sheets.Sec U

end AbSh

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Geom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse image along a geometric map

A map is specified by points-to-points and by the inverse image on charts
(over those points). To pull a sheaf back, compose on stalks; as generators,
use all composites with sections of the inverse images of charts.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

namespace Geom

variable {R : Site} {S : Site} {T : Site}
variable (f : Geom S T)
variable {A : T.pt → Type*} {B : T.pt → Type*} {C : T.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {D : S.Obj}

lemma pull_const (X : Type*) : f.pullSheets (Sheets.const T X) = Sheets.const S X :=
  Eq.symm <| Sheets.eq_of_le <| Sheets.map_from_const fun x => f.pull_global (Sheets.global_const T x)

lemma comp_assoc {Q : Site} (g : Geom R S) (h : Geom Q R) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine ext (fun _ => rfl) fun U => ?_
  change (h.pullSheets (g.pullSheets _)).Map ((g.comp h).pullSheets _) (fun _ x => x)
  rw [pull_comp]
  exact Sheets.Map.id _

end Geom

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Assoc
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheafification

For a presheaf of sets or abelian groups, its associated concrete sheaf.
Stalks are the filtered colimits over pointed neighborhoods as usual.
Unrestricted universe levels.

Use the section-to-stalk maps and the explicit equality criterion; one can
also lift compatible families of maps from presheaf sections to an arbitrary
target sheaf. This even works for a comparison over any geometric map, not
necessarily between charts (e.g., the site morphism from analytification
to the étale site).
-/

section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable (S : Site.{u})

@[implicit_reducible]
def fiber (p : S.pt) : S.Obj ⥤ Type where
  obj U := S.ptOver U p
  map f := ↾(S.map f p)
  map_id U := by ext; exact S.map_id ..
  map_comp f g := by ext; exact S.map_comp ..

instance instIsCofilteredElementsObjFiber (p : S.pt) : IsCofiltered (S.fiber p).Elements where
  nonempty := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨(S.fiber p).elementsMk U y.some⟩
  cone_objs X Y := by
    obtain ⟨W, z, f, g, h, k⟩ := S.refine_pair X.2 Y.2
    exact ⟨(S.fiber p).elementsMk W z, ⟨f,h⟩, ⟨g,k⟩, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨W, z, i, h, k⟩ := S.refine_eq f.1 g.1 X.2 (f.2.trans g.2.symm)
    exact ⟨(S.fiber p).elementsMk W z, ⟨i,h⟩, CategoryOfElements.ext _ _ _ k⟩

variable (P : S.Objᵒᵖ ⥤ Type v)

def Stalk (p : S.pt) : Type (max u v) :=
  ((CategoryOfElements.π (S.fiber p)).op ⋙ P).ColimitType

def germ {U : S.Obj} {p : S.pt} (x : S.ptOver U p) (s : P.obj (op U)) :
    S.Stalk P p :=
  ((CategoryOfElements.π (S.fiber p)).op ⋙ P).ιColimitType (op ((S.fiber p).elementsMk U x)) s

variable {U V : S.Obj} {p : S.pt}

lemma germ_map (f : V ⟶ U) (y : S.ptOver V p) (s : P.obj (op U)) :
    S.germ P y (P.map f.op s) = S.germ P (S.map f p y) s :=
  ((CategoryOfElements.π (S.fiber p)).op ⋙ P).ιColimitType_map
    (show (S.fiber p).elementsMk V y ⟶ (S.fiber p).elementsMk U (S.map f p y)
      from ⟨f, rfl⟩).op s

lemma germ_eq (x : S.ptOver U p) (s t : P.obj (op U)) :
    S.germ P x s = S.germ P x t ↔
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      P.map i.op s = P.map i.op t := by
  refine (((CategoryOfElements.π (S.fiber p)).op ⋙ P).ιColimitType_eq_iff_of_isFiltered'
    (j := op ((S.fiber p).elementsMk U x)) s t).trans ?_
  constructor
  · rintro ⟨⟨q⟩, i, e⟩
    exact ⟨q.1, q.2, i.unop.1, i.unop.2, e⟩
  · rintro ⟨V, y, i, h, e⟩
    let f : (S.fiber p).elementsMk V y ⟶ (S.fiber p).elementsMk U x := ⟨i, h⟩
    exact ⟨op ((S.fiber p).elementsMk V y), f.op, e⟩

lemma germ_surj (a : S.Stalk P p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U)), S.germ P x s = a := by
  obtain ⟨⟨q⟩, s, e⟩ :=
    ((CategoryOfElements.π (S.fiber p)).op ⋙ P).ιColimitType_jointly_surjective a
  exact ⟨q.1, q.2, s, e⟩

lemma germ_surj_over (a : S.Stalk P p) (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t, S.germ P y t = a := by
  obtain ⟨W,z,s,rfl⟩ := S.germ_surj P a
  obtain ⟨V,y,i,j,rfl,rfl⟩ := S.refine_pair x z
  exact ⟨V,y,i,rfl,_,S.germ_map P j y s⟩

lemma germ_surj₂ (Q : S.Objᵒᵖ ⥤ Type*) (a : S.Stalk P p) (b : S.Stalk Q p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U)) (t : Q.obj (op U)),
      S.germ P x s = a ∧ S.germ Q x t = b := by
  obtain ⟨V,y,s,rfl⟩ := S.germ_surj P a
  obtain ⟨U,x,i,rfl,t,e⟩ := S.germ_surj_over Q b y
  exact ⟨U,x,_,t,S.germ_map P i x s,e⟩

lemma germ_surj₃ (Q R : S.Objᵒᵖ ⥤ Type*) (a : S.Stalk P p) (b : S.Stalk Q p)
    (c : S.Stalk R p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U))
      (t : Q.obj (op U)) (v : R.obj (op U)),
      S.germ P x s = a ∧ S.germ Q x t = b ∧ S.germ R x v = c := by
  obtain ⟨V,y,s,t,rfl,rfl⟩ := S.germ_surj₂ P Q a b
  obtain ⟨U,x,i,rfl,v,e⟩ := S.germ_surj_over R c y
  exact ⟨U,x,_,_,v,S.germ_map P i x s,S.germ_map Q i x t,e⟩

section
variable (Q : S.Objᵒᵖ ⥤ Type*) {Z : Type*}
variable (m : ∀ U, S.ptOver U p → P.obj (op U) → Q.obj (op U) → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s t,
  m V y (P.map i.op s) (Q.map i.op t) = m U (S.map i p y) s t)
include h

lemma lift2_aux (x : S.ptOver U p) (s s' : P.obj (op U)) (t t' : Q.obj (op U))
    (hs : S.germ P x s = S.germ P x s') (ht : S.germ Q x t = S.germ Q x t') :
    m U x s t = m U x s' t' := by
  apply Eq.trans (b := m U x s' t)
  · obtain ⟨V,y,i,rfl,e⟩ := (S.germ_eq ..).mp hs
    rw [← h, ← h, e]
  · obtain ⟨V,y,i,rfl,e⟩ := (S.germ_eq ..).mp ht
    rw [← h, ← h, e]

lemma exists_germLift₂ (a : S.Stalk P p) (b : S.Stalk Q p) :
    ∃ z, ∀ U x s t, S.germ P x s = a → S.germ Q x t = b → z = m U x s t := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := S.germ_surj₂ P Q a b
  refine ⟨m U x s t, fun V y s' t' hs ht => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  apply lift2_aux S P Q m h
  · rw [germ_map, germ_map, hs]
  · rw [germ_map, germ_map, ht]

noncomputable def germLift₂ (a : S.Stalk P p) (b : S.Stalk Q p) : Z :=
  (S.exists_germLift₂ P Q m h a b).choose

lemma germLift₂_germ (x : S.ptOver U p) (s t) :
    S.germLift₂ P Q m h (S.germ P x s) (S.germ Q x t) = m U x s t :=
  (S.exists_germLift₂ P Q m h _ _).choose_spec _ _ _ _ rfl rfl

end

def germLift {Z : Type*} (m : ∀ U, S.ptOver U p → P.obj (op U) → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
      m V y (P.map i.op s) = m U (S.map i p y) s) :
    S.Stalk P p → Z :=
  ((CategoryOfElements.π (S.fiber p)).op ⋙ P).descColimitType {
    pt := Z
    ι j := m _ j.unop.2
    ι_naturality {_ j'} f := funext fun x =>
      (h f.unop.1 j'.unop.2 x).trans
        (congrArg (fun y => m _ y x) f.unop.2) }

def assocBasis : Sheets.Basis (S.Stalk P) where
  Basic {U} s := ∃ t : P.obj (op U), (fun _ x => S.germ P x t) = s
  res i _ hs := by
    obtain ⟨t,rfl⟩ := hs
    exact ⟨P.map i.op t, funext fun _ => funext fun x => S.germ_map P i x t⟩
  exists_basic a := by
    obtain ⟨U,x,s,e⟩ := S.germ_surj P a
    exact ⟨U,x,_, ⟨s,rfl⟩,e⟩
  local_eq hs ht _ x h := by
    obtain ⟨s,rfl⟩ := hs
    obtain ⟨t,rfl⟩ := ht
    obtain ⟨V,y,i,e,e'⟩ := (S.germ_eq P x s t).mp h
    exact ⟨V,y,i,e,fun q z => (S.germ_eq ..).mpr ⟨V,z,i,rfl,e'⟩⟩

def assocSheets : Sheets (S.Stalk P) := (S.assocBasis P).generate

lemma germ_good (s : P.obj (op U)) :
    (S.assocSheets P).Good (fun _ x => S.germ P x s) :=
  (S.assocBasis P).good ⟨s,rfl⟩

lemma assoc_map {A : S.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P p → A p}
    (h : ∀ U (s : P.obj (op U)), a.Good (fun q x => m q (S.germ P x s))) :
    (S.assocSheets P).Map a m :=
  (S.assocBasis P).map (by rintro U _ ⟨s,rfl⟩; exact h U s)

lemma assoc_map₂ (Q : S.Objᵒᵖ ⥤ Type*) {A : S.pt → Type*} {a : Sheets A}
    {m : ∀ p, S.Stalk P p → S.Stalk Q p → A p}
    (h : ∀ U (s : P.obj (op U)) (t : Q.obj (op U)),
      a.Good (fun q x => m q (S.germ P x s) (S.germ Q x t))) :
    (S.assocSheets P).Map₂ (S.assocSheets Q) a m :=
  (S.assocBasis P).map₂ (S.assocBasis Q)
    (by rintro U _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact h U s t)

/-- Even after inverse image, the sheaf is generated by the sections coming
from charts. It suffices that a putative map is well-defined on stalks and
that it is a sheaf map on these generators: enough extend across every point. -/
lemma pull_assoc_map {R : Site} (f : Geom R S)
    {A : R.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P (f p) → A p}
    (h : ∀ U (s : P.obj (op U)), (f.over U).Map a (fun p x => m p (S.germ P x s))) :
    (f.pullSheets (S.assocSheets P)).Map a m := by
  intro D t ht
  apply a.locality
  intro p x
  obtain ⟨U,y,s,e⟩ := S.germ_surj P (t p x)
  obtain ⟨E,z,i,rfl,u,hu,rfl⟩ := (f.over U).exists_good_over x y
  obtain ⟨E',z',j,rfl,he⟩ :=
    (f.pullSheets (S.assocSheets P)).local_eq (f.pull_good hu (S.germ_good P s)) (ht.res i) z e
  refine ⟨E',z',j ≫ i,R.map_comp ..,((h U s hu).res j).congr fun q z => ?_⟩
  simpa using congrArg (m q) (he q z)

section

variable (M : S.Objᵒᵖ ⥤ AddCommGrpCat.{v})

def AbStalk (p : S.pt) : Type (max u v) :=
  S.Stalk (M ⋙ forget _) p

def germ₀ (x : S.ptOver U p) : M.obj (op U) → S.AbStalk M p :=
  S.germ (M ⋙ forget _) x

lemma germ₀_map (i : V ⟶ U) (y : S.ptOver V p) (s : M.obj (op U)) :
    S.germ₀ M y (M.map i.op s) = S.germ₀ M (S.map i p y) s :=
  S.germ_map (M ⋙ forget _) i y s

lemma germ₀_zero_eq (x : S.ptOver U p) (y : S.ptOver V p) :
    S.germ₀ M x 0 = S.germ₀ M y 0 := by
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← germ₀_map, ← germ₀_map]
  simp

noncomputable instance instZeroAbStalk : Zero (S.AbStalk M p) :=
  ⟨S.germ₀ M (S.inhabited p).choose_spec.some 0⟩

lemma germ₀_zero (x : S.ptOver U p) : S.germ₀ M x 0 = 0 :=
  S.germ₀_zero_eq M x _

noncomputable instance instAddAbStalk : Add (S.AbStalk M p) :=
  ⟨S.germLift₂ (M ⋙ forget _) (M ⋙ forget _)
    (fun U x (s t : M.obj (op U)) => S.germ₀ M x (s+t))
    (by
      intro U V i y s t
      rw [← germ₀_map, map_add]
      rfl)⟩

lemma germ₀_add (x : S.ptOver U p) (s t : M.obj (op U)) :
    S.germ₀ M x (s+t) = S.germ₀ M x s + S.germ₀ M x t := by
  symm
  exact S.germLift₂_germ (M ⋙ forget _) (M ⋙ forget _) _ _ x s t

instance instNegAbStalk : Neg (S.AbStalk M p) :=
  ⟨S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (-s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_neg]
      rfl)⟩

lemma germ₀_neg (x : S.ptOver U p) (s : M.obj (op U)) :
    S.germ₀ M x (-s) = -S.germ₀ M x s := rfl

instance instNSMulAbStalk : NSMul (S.AbStalk M p) :=
  ⟨fun n => S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (n • s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_nsmul]
      rfl)⟩

lemma germ₀_nsmul (x : S.ptOver U p) (n : ℕ) (s : M.obj (op U)) :
    S.germ₀ M x (n • s) = n • S.germ₀ M x s := rfl

instance instZSMulAbStalk : ZSMul (S.AbStalk M p) :=
  ⟨fun n => S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (n • s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_zsmul]
      rfl)⟩

lemma germ₀_zsmul (x : S.ptOver U p) (n : ℤ) (s : M.obj (op U)) :
    S.germ₀ M x (n • s) = n • S.germ₀ M x s := rfl

lemma germ₀_surj₃ (a b c : S.AbStalk M p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t v : M.obj (op U)),
      S.germ₀ M x s = a ∧ S.germ₀ M x t = b ∧ S.germ₀ M x v = c :=
  S.germ_surj₃ (M ⋙ forget _) (M ⋙ forget _) (M ⋙ forget _) a b c

noncomputable instance instAddCommGroupAbStalk : AddCommGroup (S.AbStalk M p) where
  nsmul_zero a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_nsmul, zero_nsmul, germ₀_zero]
  nsmul_succ n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_nsmul, succ_nsmul, germ₀_add, germ₀_nsmul]
  zsmul_zero' a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    simp [← germ₀_zsmul, germ₀_zero]
  zsmul_succ' n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_zsmul, ← germ₀_zsmul, ← germ₀_add, SubNegMonoid.zsmul_succ']
  zsmul_neg' n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_zsmul, ← germ₀_zsmul, ← germ₀_neg, SubNegMonoid.zsmul_neg']
  add_assoc a b c := by
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := S.germ₀_surj₃ M a b c
    simp only [← germ₀_add, add_assoc]
  add_comm a b := by
    obtain ⟨_,_,_,_,_,rfl,rfl,_⟩ := S.germ₀_surj₃ M a b a
    rw [← germ₀_add, ← germ₀_add, add_comm]
  zero_add a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← S.germ₀_zero M x, ← germ₀_add, zero_add]
  add_zero a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← S.germ₀_zero M x, ← germ₀_add, add_zero]
  neg_add_cancel a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_neg, ← germ₀_add, neg_add_cancel, germ₀_zero]

noncomputable def abGerm (x : S.ptOver U p) : M.obj (op U) →+ S.AbStalk M p where
  toFun := S.germ₀ M x
  map_zero' := by exact S.germ₀_zero M x
  map_add' := by exact S.germ₀_add M x

theorem abGerm_map (i : V ⟶ U) (y : S.ptOver V p) (s : M.obj (op U)) :
    S.abGerm M y (M.map i.op s) = S.abGerm M (S.map i p y) s :=
  S.germ₀_map M i y s

theorem abGerm_eq (x : S.ptOver U p) (s t : M.obj (op U)) :
    S.abGerm M x s = S.abGerm M x t ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        M.map i.op s = M.map i.op t :=
  S.germ_eq (M ⋙ forget _) x s t

theorem abGerm_surj (a : S.AbStalk M p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : M.obj (op U)), S.abGerm M x s = a :=
  S.germ_surj (M ⋙ forget _) a

@[implicit_reducible]
noncomputable def assocAb : AbSh S where
  stalk p := AddCommGrpCat.of (S.AbStalk M p)
  sheets := S.assocSheets (M ⋙ forget _)
  additive := by
    constructor
    · intro U
      exact (S.germ_good (M ⋙ forget _) (U := U) (0 : M.obj (op U))).congr
        (fun _ x => S.germ₀_zero M x)
    · refine S.assoc_map₂ (M ⋙ forget _) (M ⋙ forget _)
        (m := fun p (s t : S.AbStalk M p) => s+t) ?_
      intro U s t
      change M.obj (op U) at s t
      exact (S.germ_good (M ⋙ forget _) (U := U) (s+t)).congr
        (fun _ x => S.germ₀_add M x s t)
    · refine S.assoc_map (M ⋙ forget _) (m := fun p (s : S.AbStalk M p) => -s) ?_
      intro U s
      change M.obj (op U) at s
      exact S.germ_good (M ⋙ forget _) (U := U) (-s)

lemma abGerm_good (s : M.obj (op U)) :
    (S.assocAb M).sheets.Good (fun _ x => S.abGerm M x s) :=
  S.germ_good (M ⋙ forget _) s

end

end OAI.NumberTheory.Transcendence.Site
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_CxSh
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSub _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instZero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleH _root_.OAI.NumberTheory.Transcendence.Cx.moduleHComm _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HSemilinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.fSemilinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.NatX.add_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.id_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.ofNatTrans_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.smulMap_f_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complexes of sheaves and arrows

`CxSh.Hom` = chain map.
`CxSh.Arrow A B` = over a geometric map `base` **from B's site to A's site**;
sends sections of A to sections of B (over pulled-back domains).
`Sh.Piece f U V` = over `f : Geom S T`, a morphism **from V to the
inverse image of U**. Thus an Arrow and a Piece with the same orientations
give a section map from sections of A over U to sections of B over V.

No boundedness conventions in this file.
-/

section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v
variable {S : Site} {T : Site} {R : Site} {Q : Site}

structure CxSh (S : Site.{u}) where
  stalk : S.pt → Cx.{v}
  sheets (i : ℤ) : Sheets (fun p => (stalk p).E i)
  additive (i : ℤ) : (sheets i).Additive
  d_map {i j} (h : i+1=j) : (sheets i).Map (sheets j) (fun p => (stalk p).d h)

attribute [instance] CxSh.additive

namespace CxSh

@[implicit_reducible]
def term (A : CxSh S) (i : ℤ) : AbSh S :=
  ⟨_, A.sheets i, A.additive i⟩

structure Hom (A : CxSh S) (B : CxSh S) where
  app (p : S.pt) : A.stalk p ⟶ₖ B.stalk p
  map (i : ℤ) : (A.sheets i).Map (B.sheets i) (fun p => (app p).f i)

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S} {D : CxSh S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {f g : A.Hom B} (h : ∀ p, f.app p = g.app p) : f = g :=
  app_injective (funext h)

def id (A : CxSh S) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), fun i => (g.map i).comp (f.map i)⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ _ => Sheets.good_zero _ _⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun i _ _ hs => (f.map i hs).add (g.map i hs)⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun i _ _ hs => (f.map i hs).neg⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun i _ _ hs => (f.map i hs).sub (g.map i hs)⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun i _ _ hs => (f.map i hs).nsmul n⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun i _ _ hs => (f.map i hs).zsmul z⟩⟩

instance instAddCommGroup : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

end CxSh

@[implicit_reducible]
def Geom.pullCx (f : Geom S T) (A : CxSh T) : CxSh S where
  stalk p := A.stalk (f p)
  sheets i := f.pullSheets (A.sheets i)
  additive i := f.pull_additive (A.sheets i)
  d_map h := f.pull_map (A.d_map h)

namespace CxSh

structure Arrow (A : CxSh T) (B : CxSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) ⟶ₖ B.stalk p
  map (i : ℤ) : (base.pullSheets (A.sheets i)).Map (B.sheets i)
    (fun p => (app p).f i)

@[implicit_reducible]
def Hom.arrow {A : CxSh S} {B : CxSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map i := by rw [Geom.pull_id]; exact u.map i

namespace Arrow

variable {A : CxSh T} {B : CxSh S} {C : CxSh R} {D : CxSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullCx A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

@[implicit_reducible]
def id (A : CxSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map i := (u.map i).pull_trans (v.map i)

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (Geom.comp_assoc ..).symm fun _ => .refl _

end Arrow

@[implicit_reducible]
def sectionCx (A : CxSh S) (U : Sh S) : Cx where
  E i := AddCommGrpCat.of (U.sheets.Hom (A.sheets i))
  d h := {
    toFun := fun x => ⟨fun p y => (A.stalk p).d h (x p y), (A.d_map h).comp x.map⟩
    map_zero' := Sheets.Hom.ext (funext fun _ => funext fun _ => map_zero _)
    map_add' := fun _ _ => Sheets.Hom.ext (funext fun _ => funext fun _ => map_add _ _ _) }
  d_d _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_d ..)

end CxSh

namespace Sh

structure Piece (f : Geom S T) (U : Sh T) (V : Sh S) where
  app (p : S.pt) : V p → U (f p)
  map : V.sheets.Map (f.pullSheets U.sheets) app

namespace Piece

variable {f : Geom S T} {g : Geom R S}
variable {U : Sh T} {V : Sh S} {W : Sh R}

def ofHom {U : Sh T} {V : Sh T} (i : V.Hom U) : Piece (.id T) U V :=
  ⟨i.app, by rw [Geom.pull_id]; exact i.map⟩

def id (U : Sh T) : Piece (.id T) U U :=
  ofHom (Sheets.id _)

def unit (f : Geom S T) (V : Sh S) : Piece f (Sh.const T Unit) V :=
  ⟨fun _ _ => (), by
    change V.sheets.Map (f.pullSheets (Sheets.const T Unit)) _
    rw [f.pull_const]
    exact fun _ _ _ => Sheets.global_const S () _⟩

@[ext] lemma ext {i j : Piece f U V} (h : ∀ p x, i.app p x = j.app p x) : i = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  obtain rfl : i = j := funext fun p => funext (h p)
  rfl

end Piece

end Sh

namespace CxSh

variable {U : Sh T} {V : Sh S}
variable {A : CxSh T} {B : CxSh S}

def sectionEval (A : CxSh T) (U : Sh T) (p : T.pt) (x : U p) :
    A.sectionCx U ⟶ₖ A.stalk p where
  f i := Sheets.evalAdd _ (A.sheets i) p x
  comm _ _ := rfl

lemma section_ext {i : ℤ} {s t : (A.sectionCx U).E i}
    (h : ∀ p x, (A.sectionEval U p x).f i s = (A.sectionEval U p x).f i t) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (h p))

lemma map_sectionEval {i : ℤ} (s : (A.sectionCx U).E i) :
    U.sheets.Map (A.sheets i) (fun p x => (A.sectionEval U p x).f i s) :=
  Sheets.Hom.map s

def mkSection (A : CxSh T) {i : ℤ} (s : ∀ p, U p → (A.stalk p).E i)
    (hs : U.sheets.Map (A.sheets i) s) : (A.sectionCx U).E i :=
  ⟨s, hs⟩

namespace Arrow

def onSection (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    A.sectionCx U ⟶ₖ B.sectionCx V where
  f i := {
    toFun := fun s =>
      B.mkSection
        (fun p x => (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i s))
        (((u.map i).comp (u.base.pull_map (A.map_sectionEval s))).comp k.map)
    map_zero' := by
      apply section_ext
      intro p x
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i 0) = _
      rw [map_zero, map_zero, map_zero]
    map_add' := by
      intro s t
      apply section_ext
      intro p x
      rw [map_add]
      change (u.app p).f i ((A.sectionEval U _ (k.app p x)).f i (s+t)) = _
      rw [map_add, map_add]
      rfl }
  comm h s :=
    section_ext fun p x => (u.app p).comm h _

end Arrow

abbrev globalCx (A : CxSh S) := A.sectionCx (Sh.const S Unit)

@[implicit_reducible]
def const (S : Site) (X : Cx) : CxSh S where
  stalk _ := X
  sheets i := Sheets.const S (X.E i)
  additive _ := Sheets.const_additive S _
  d_map _ := Sheets.map_const S _

@[implicit_reducible]
def Arrow.const (f : Geom S T) {X : Cx} {Y : Cx} (u : X ⟶ₖ Y) :
    (CxSh.const T X).Arrow (CxSh.const S Y) where
  base := f
  app _ := u
  map i := by
    change (f.pullSheets (Sheets.const _ _)).Map (Sheets.const _ _) _
    rw [f.pull_const]
    exact Sheets.map_const S (u.f i)

end CxSh
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_AssocCx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaf complexes generated by presheaves

* `S.assocCx P`: Sheafified stalkwise complex.
* `S.cxGerm P x`: germ chain map into a stalk.
* `S.assocUnit P`: presheaf sections to sections.
* `S.liftArrow P f k`: map out over a geometric map f. Its effect on germs is by definition
  evaluation of the corresponding presheaf map.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

universe u

@[implicit_reducible]
def Cx.atDegree (i : ℤ) : Cx.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.E i
  map f := AddCommGrpCat.ofHom (f.f i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Defeq the composite with `atDegree`, with better reducibility. -/
@[implicit_reducible]
def Cx.familyAt {I : Type*} [Category* I] (P : I ⥤ Cx) (i : ℤ) : I ⥤ AddCommGrpCat where
  obj U := (P.obj U).E i
  map f := (P ⋙ Cx.atDegree i).map f
  map_id U := (P ⋙ Cx.atDegree i).map_id U
  map_comp f g := (P ⋙ Cx.atDegree i).map_comp f g

namespace Geom
variable {S : Site} {T : Site} (f : Geom S T)

abbrev overSh (U : T.Obj) : Sh S := ⟨_, f.over U⟩

def overHom {U V : T.Obj} (i : U ⟶ V) : (f.overSh U).Hom (f.overSh V) :=
  ⟨_, f.map i⟩

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Linear
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.single.instScalarOfModule _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_cl _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.cycle _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constant scalars in the sheaf formalism

AbSh.Scalar, CxSh.Scalar (analogous to Cx.Scalar): action of a ring on the
sheaf, in particular on all sections, induced by stalk actions.

As usual, provide Scalar instances only for canonical actions, and take
care with ℤ. Use `def` with implicit_reducible for noncanonical actions.
In particular if you do provide an instance over a ring of sections,
make sure its action on sections agrees definitionally with the pointwise
one in case both exist (see Sheets.HasSMul in the ModSh library).

This file also handles semilinearity and the induced Cx.Scalar actions on
sections, and Scalar for associated sheaves of complexes with ScalarF.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {K : Type*} {L : Type*} {M : Type*}

namespace Sheets

variable {A : S.pt → Type*}

/-- A constant action respects sections. -/
class HasScalar (a : Sheets A) (K : Type*) [∀ p, SMul K (A p)] : Prop where
  map (r : K) : a.Map a (fun _ => (r • ·))

lemma map_scalar [∀ p, SMul K (A p)] (a : Sheets A) [h : a.HasScalar K] (r : K) :
    a.Map a (fun _ => (r • ·)) := h.map r

variable {a : Sheets A} {D : S.pt → Type*} {d : Sheets D}

section
variable [∀ p, SMul K (A p)] [a.HasScalar K]

instance (priority := low) instScalarSMulHom : SMul K (d.Hom a) where
  smul r f := ⟨r • f.app, (a.map_scalar r).comp f.map⟩

end

section
variable [∀ p, AddCommGroup (A p)] [a.Additive]

instance (priority := low) instScalarModuleHom [Semiring K] [∀ p, Module K (A p)] [a.HasScalar K] :
    Module K (d.Hom a) :=
  Function.Injective.module K { toFun := Hom.app, map_zero' := rfl, map_add' := fun _ _ => rfl }
    Hom.app_injective (fun _ _ => rfl)

instance instHasScalarNat : a.HasScalar ℕ where map n _ _ h := h.nsmul n

instance instHasScalarInt : a.HasScalar ℤ where map z _ _ h := h.zsmul z

end

end Sheets

variable [Ring K] [Ring L] [Ring M]

namespace AbSh

class Scalar (A : AbSh S) (K : Type*) [Ring K] where
  [inst (p : S.pt) : Module K (A.stalk p)]
  map (r : K) : A.sheets.Map A.sheets (fun _ => (r • ·))

attribute [implicit_reducible] Scalar.inst
attribute [instance low] Scalar.inst

variable (A : AbSh S)

instance instHasScalarCarrierStalkSheets [h : A.Scalar K] : A.sheets.HasScalar K := ⟨h.map⟩

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  map z := A.sheets.map_scalar z

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  inst _ := Module.compHom _ σ
  map r := A.sheets.map_scalar (σ r)

end AbSh

namespace CxSh

class Scalar (A : CxSh S) (K : Type*) [Ring K] where
  [scalar (p : S.pt) : (A.stalk p).Scalar K]
  map (i : ℤ) (r : K) : (A.sheets i).Map (A.sheets i) (fun _ => (r • ·))

attribute [implicit_reducible] Scalar.scalar
attribute [instance low] Scalar.scalar

section

variable (A : CxSh S)

@[implicit_reducible] def scalarInt : A.Scalar ℤ where
  scalar _ := Cx.scalarInt _
  map i z := (A.sheets i).map_scalar z

instance instHasScalarCarrierEStalkSheets [h : A.Scalar K] (i : ℤ) : (A.sheets i).HasScalar K := ⟨h.map i⟩

@[implicit_reducible] def compHom [A.Scalar L] (σ : K →+* L) : A.Scalar K where
  scalar _ := Cx.compHom _ σ
  map i r := (A.sheets i).map_scalar (σ r)

variable [A.Scalar K]

instance instScalarSectionCx (U : Sh S) : (A.sectionCx U).Scalar K where
  inst i := (inferInstance : Module K (U.sheets.Hom (A.sheets i)))
  d_smul _ _ _ := Sheets.Hom.ext (funext fun _ => funext fun _ => Cx.d_smul ..)

@[simp] lemma eval_scalar (U : Sh S) (p x i) (r : K) (s) :
    (A.sectionEval U p x).f i (r • s) = r • (A.sectionEval U p x).f i s := rfl

end

end CxSh


namespace Site

variable (S) (N : S.Objᵒᵖ ⥤ AddCommGrpCat)
variable [∀ U, Module K (N.obj U)]

section
variable (h : ∀ ⦃U V⦄ (i : U ⟶ V) (r : K) x,
  N.map i (r • x) = r • N.map i x)

@[implicit_reducible]
def abAct (p : S.pt) (r : K) : S.AbStalk N p → S.AbStalk N p :=
  S.germLift (N ⋙ forget _)
    (fun U x (s : N.obj (op U)) => S.germ₀ N x (r • s))
    (by
      intro U V i y s
      change S.abGerm N y (r • N.map i.op s) = _
      rw [← h, abGerm_map]
      rfl)

lemma abAct_germ {U : S.Obj} {p : S.pt} (x : S.ptOver U p) (r : K) (s) :
    S.abAct N h p r (S.abGerm N x s) = S.abGerm N x (r • s) := rfl

@[implicit_reducible]
def abModule (p : S.pt) : Module K (S.AbStalk N p) where
  smul := S.abAct N h p
  one_smul t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abAct N h p _ _ = _
    rw [abAct_germ, one_smul]
  mul_smul a b t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((a*b) • s) = S.abGerm N x (a • b • s)
    rw [mul_smul]
  smul_zero r := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    change S.abAct N h p _ _ = _
    rw [← map_zero (S.abGerm N x), abAct_germ, smul_zero]
  smul_add r a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ :
        ∃ (U : S.Obj) (x : S.ptOver U p) (s t : N.obj (op U)),
          S.abGerm N x s = a ∧ S.abGerm N x t = b :=
      S.germ_surj₂ (N ⋙ forget _) (N ⋙ forget _) a b
    rw [← map_add]
    change S.abGerm N x (r • (s+t)) = S.abGerm N x (r • s) + S.abGerm N x (r • t)
    rw [smul_add, map_add]
  add_smul a b t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((a+b) • s) = S.abGerm N x (a • s) + S.abGerm N x (b • s)
    rw [add_smul, map_add]
  zero_smul t := by
    obtain ⟨U,x,s,rfl⟩ := S.abGerm_surj N t
    change S.abGerm N x ((0 : K) • s) = 0
    rw [zero_smul, map_zero]

@[implicit_reducible]
def assocAbScalar : (S.assocAb N).Scalar K where
  inst := S.abModule N h
  map r := S.assoc_map (N ⋙ forget _)
    (fun U (s : N.obj (op U)) => S.abGerm_good N (r • s))

end

end Site

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_notMem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.sec_extend _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {p : S.pt} {U V : S.Obj}

lemma exists_sec (a : Sheets A) (x : A p) :
    ∃ (U : S.Obj) (y : S.ptOver U p) (s : a.Sec U), s p y = x := by
  obtain ⟨U,y,s,hs,e⟩ := a.exists_good x
  exact ⟨U,y,a.mkSec s hs,e⟩

lemma exists_sec_over (a : Sheets A) (x : S.ptOver U p) (t : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : a.Sec V, s p y = t := by
  obtain ⟨V,y,i,e,s,hs,e'⟩ := a.exists_good_over x t
  exact ⟨V,y,i,e,a.mkSec s hs,e'⟩

lemma local_res_eq (x : S.ptOver U p) (s t : a.Sec U) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ s.res i = t.res i := by
  obtain ⟨V,y,i,e,h⟩ := a.local_eq s.good t.good x h
  exact ⟨V,y,i,e,by ext; apply h⟩

section

variable {Z : Type*}
variable (g : ∀ U, S.ptOver U p → a.Sec U → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
  g V y (s.res i) = g U (S.map i p y) s)
include h

lemma exists_secLift (v : A p) :
    ∃ z, ∀ U x (s : a.Sec U), s p x = v → z = g U x s := by
  obtain ⟨U,x,s,rfl⟩ := a.exists_sec v
  refine ⟨g U x s, fun V y t he => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  obtain ⟨W',z',k,rfl,e⟩ := local_res_eq z (s.res i) (t.res j) he.symm
  rw [← h, ← h, e]

def secLift (v : A p) : Z := (exists_secLift g h v).choose

lemma secLift_app (x : S.ptOver U p) (s : a.Sec U) :
    secLift g h (s p x) = g U x s :=
  (exists_secLift g h _).choose_spec _ _ _ rfl

end

variable (g : ∀ U, a.Sec U → b.Sec U)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) s, g V (s.res i) = (g U s).res i)

/-- Natural transformations define maps. -/
def ofCharts : a.Hom b where
  app p := secLift (fun U x s => g U s p x)
    (fun _ _ i _ _ => by rw [h]; rfl)
  map _ s hs := (g _ (a.mkSec s hs)).good.congr fun _ x =>
    by symm; exact secLift_app _ _ x (a.mkSec s hs)

lemma ofCharts_app (x : S.ptOver U p) (s : a.Sec U) :
    ofCharts g h p (s p x) = g U s p x :=
  by simp [ofCharts, secLift_app]

lemma ofCharts_comp (s : a.Sec U) :
    (ofCharts g h).comp s = g U s := by ext; exact ofCharts_app g h _ _

end Sheets

namespace Geom

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)
variable {A : S.pt → Type w} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

def pushSetsPre (a : Sheets A) : T.Objᵒᵖ ⥤ Type (max u w) where
  obj U := (f.over U.unop).Hom a
  map i := ↾(fun s => s.comp (f.overHom i.unop))
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

def Push (a : Sheets A) (q : T.pt) : Type (max u v w) :=
  T.Stalk (f.pushSetsPre a) q

def pushSheets (a : Sheets A) : Sheets (f.Push a) :=
  T.assocSheets (f.pushSetsPre a)

@[implicit_reducible]
def pushSh (A : Sh S) : Sh T :=
  ⟨_, f.pushSheets A.sheets⟩

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushGerm (x : T.ptOver U q) (s : (f.over U).Hom a) : f.Push a q :=
  T.germ (f.pushSetsPre a) x s

lemma pushGerm_res (i : V ⟶ U) (y : T.ptOver V q) (s : (f.over U).Hom a) :
    f.pushGerm y (s.comp (f.overHom i)) = f.pushGerm (T.map i q y) s :=
  T.germ_map (f.pushSetsPre a) i y s

lemma pushGerm_surj (z : f.Push a q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a), f.pushGerm x s = z :=
  T.germ_surj (f.pushSetsPre a) z

lemma pushGerm_surj₂ (z : f.Push a q) (z' : f.Push b q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' :=
  T.germ_surj₂ (f.pushSetsPre a) (f.pushSetsPre b) z z'

lemma pushGerm_surj₃ (z : f.Push a q) (z' : f.Push b q) (z'' : f.Push c q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b)
      (u : (f.over U).Hom c),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' ∧ f.pushGerm x u = z'' :=
  T.germ_surj₃ (f.pushSetsPre a) (f.pushSetsPre b) (f.pushSetsPre c) z z' z''

lemma pushGerm_good (s : (f.over U).Hom a) :
    (f.pushSheets a).Good (fun _ x => f.pushGerm x s) :=
  T.germ_good (f.pushSetsPre a) s

def pushSec (s : (f.over U).Hom a) : (f.pushSheets a).Sec U :=
  Sheets.mkSec _ _ (f.pushGerm_good s)

@[simp] lemma pushSec_app (s : (f.over U).Hom a) (x : T.ptOver U q) :
    f.pushSec s q x = f.pushGerm x s := rfl

def pushLift {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s, g V y (s.comp (f.overHom i)) = g U (T.map i q y) s) :
    f.Push a q → Z :=
  T.germLift (f.pushSetsPre a) g h

def counit (a : Sheets A) : (f.pullSheets (f.pushSheets a)).Hom a where
  app p := f.pushLift (fun _ x s => s p x) (by intros; rfl)
  map := T.pull_assoc_map (f.pushSetsPre a) f (fun U (s : (f.over U).Hom a) => s.map)

variable {D : T.pt → Type*} {d : Sheets D}

def transpose (s : (f.pullSheets d).Hom a) : d.Hom (f.pushSheets a) :=
  Sheets.ofCharts (fun _ t => f.pushSec (s.comp (f.pullSec t)))
    (fun _ _ i t => by
      ext; exact f.pushGerm_res i _ (s.comp (f.pullSec t)))

lemma transpose_app (s : (f.pullSheets d).Hom a) (x : T.ptOver U q) (t : d.Sec U) :
    f.transpose s q (t q x) = f.pushGerm x (s.comp (f.pullSec t)) := by
  rw [transpose, Sheets.ofCharts_app]
  rfl

lemma counit_transpose (s : (f.pullSheets d).Hom a) (p : S.pt) (x : D (f p)) :
    f.counit a p (f.transpose s (f p) x) = s p x := by
  obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
  rw [transpose_app]
  rfl

lemma transpose_counit (a : Sheets A) :
    f.transpose (f.counit a) = (f.pushSheets a).id := by
  ext q x
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj x
  exact f.transpose_app _ x (f.pushSec s)

def fromPushSec (s : (f.pushSheets a).Sec U) : (f.over U).Hom a :=
  (f.counit a).comp (f.pullSec s)

@[simp] lemma fromPushSec_pushSec (s : (f.over U).Hom a) :
    f.fromPushSec (f.pushSec s) = s := rfl

lemma pushGerm_fromPushSec (x : T.ptOver U q) (s : (f.pushSheets a).Sec U) :
    f.pushGerm x (f.fromPushSec s) = s q x := by
  have h := f.transpose_app (f.counit a) x s
  rw [transpose_counit] at h
  exact h.symm

@[simp] lemma pushSec_fromPushSec (s : (f.pushSheets a).Sec U) :
    f.pushSec (f.fromPushSec s) = s := by
  ext; exact f.pushGerm_fromPushSec ..

def adj (d : Sheets D) (a : Sheets A) :
    (f.pullSheets d).Hom a ≃ d.Hom (f.pushSheets a) where
  toFun := f.transpose
  invFun s := (f.counit a).comp (f.pullHom s)
  left_inv _ := by ext; exact f.counit_transpose ..
  right_inv s := by
    ext q x
    obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
    rw [transpose_app]
    exact f.pushGerm_fromPushSec x (s.comp t)

def pushHom (u : a.Hom b) : (f.pushSheets a).Hom (f.pushSheets b) where
  app _ := f.pushLift (fun _ x s => f.pushGerm x (u.comp s))
    (fun _ _ i _ s => f.pushGerm_res i _ (u.comp s))
  map := T.assoc_map (f.pushSetsPre a) (fun _ s => f.pushGerm_good (u.comp s))

def pushGlobal {s : ∀ p, A p} (h : a.Global s) : (f.pushSheets a).Sections :=
  f.transpose ⟨fun p _ => s p, fun _ _ _ => h _⟩

lemma pushGlobal_app {s : ∀ p, A p} (h : a.Global s) (x : T.ptOver U q) :
    f.pushGlobal h q () =
      f.pushGerm x ⟨fun p _ => s p, fun _ _ _ => h _⟩ :=
  f.transpose_app _ x ((Sheets.const T Unit).mkSec _ (Sheets.global_const T () U))

end Geom

namespace Sheets

def Map₂.post {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)
    {D : S.pt → Type*} {d : Sheets D}
    (s : d.Hom a) (t : d.Hom b) : d.Hom c :=
  ⟨fun p x => m p (s p x) (t p x), fun _ _ hu => h (s.map hu) (t.map hu)⟩

end Sheets

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)

def pushOp₂ (q : T.pt) : f.Push a q → f.Push b q → f.Push c q :=
  T.germLift₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ x s t => f.pushGerm x (h.post s t))
    (fun _ _ i y s t => f.pushGerm_res i y (h.post s t))

lemma pushOp₂_germ (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b) :
    f.pushOp₂ h q (f.pushGerm x s) (f.pushGerm x t) = f.pushGerm x (h.post s t) := by
  erw [pushOp₂, pushGerm, pushGerm, Site.germLift₂_germ]

lemma map_pushOp₂ : (f.pushSheets a).Map₂ (f.pushSheets b) (f.pushSheets c) (f.pushOp₂ h) :=
  T.assoc_map₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ s t => (f.pushGerm_good (h.post s t)).congr (fun _ x => (f.pushOp₂_germ h x s t).symm))

lemma counit_pushOp₂ (x : f.Push a (f p)) (y : f.Push b (f p)) :
    f.counit c p (f.pushOp₂ h (f p) x y) = m p (f.counit a p x) (f.counit b p y) := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [pushOp₂_germ]
  rfl

end

section

variable [∀ p, AddCommGroup (A p)]

@[implicit_reducible]
def pushAbPre (a : Sheets A) [a.Additive] : T.Objᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ((f.over U.unop).Hom a)
  map i := AddCommGrpCat.ofHom {
    toFun := fun s => s.comp (f.overHom i.unop)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

variable [ha : a.Additive]

instance instAddCommGroupPush : AddCommGroup (f.Push a q) :=
  let x := (T.inhabited q).choose_spec.some
  { (inferInstance : AddCommGroup (T.AbStalk (f.pushAbPre a) q)) with
    zero := f.pushGerm x 0
    add := f.pushOp₂ (a := a) (b := a) (c := a) ha.add q
    neg := f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q
    sub := fun y z =>
      f.pushOp₂ (a := a) (b := a) (c := a) ha.add q y
        (f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q z)
    nsmul := fun n => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar n⟩ q
    zsmul := fun z => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar z⟩ q }

instance instAdditivePushPushSheets : (f.pushSheets a).Additive :=
  (T.assocAb (f.pushAbPre a)).additive

def pushGermAdd (x : T.ptOver U q) : (f.over U).Hom a →+ f.Push a q :=
  T.abGerm (f.pushAbPre a) x

@[simp] lemma pushGermAdd_apply (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGermAdd x s = f.pushGerm x s := rfl

@[simp] lemma pushGerm_zero (x : T.ptOver U q) :
    f.pushGerm (a := a) x 0 = 0 := map_zero (f.pushGermAdd x)

@[simp] lemma pushGerm_add (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s+t) = f.pushGerm x s + f.pushGerm x t :=
  map_add (f.pushGermAdd x) s t

@[simp] lemma pushGerm_neg (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGerm x (-s) = -f.pushGerm x s := rfl

@[simp] lemma pushGerm_sub (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s-t) = f.pushGerm x s - f.pushGerm x t :=
  map_sub (f.pushGermAdd x) s t

@[simp] lemma counit_zero (p : S.pt) : f.counit a p 0 = 0 := by
  obtain ⟨U,⟨x⟩⟩ := T.inhabited (f p)
  rw [← f.pushGerm_zero x]
  rfl

@[simp] lemma counit_add (x y : f.Push a (f p)) :
    f.counit a p (x+y) = f.counit a p x + f.counit a p y := by
  obtain ⟨U,z,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [← pushGerm_add]
  rfl

def counitAdd (p : S.pt) : f.Push a (f p) →+ A p :=
  ⟨⟨f.counit a p, f.counit_zero p⟩, f.counit_add⟩

@[simp] lemma counitAdd_apply (x : f.Push a (f p)) :
    f.counitAdd p x = f.counit a p x := rfl

variable {D : T.pt → Type*} {d : Sheets D}

variable {K : Type*} [Ring K] [∀ p, Module K (A p)] [a.HasScalar K]

instance (priority := low) instModulePush : Module K (f.Push a q) :=
  letI : ∀ U, Module K ((f.pushAbPre a).obj U) :=
    fun U => (inferInstance : Module K ((f.over U.unop).Hom a))
  { T.abModule (f.pushAbPre a) (fun _ _ _ _ _ => rfl) q with
    smul := fun r => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar r⟩ q }

@[simp] lemma pushGerm_scalar (x : T.ptOver U q) (r : K) (s : (f.over U).Hom a) :
    f.pushGerm x (r • s) = r • f.pushGerm x s := rfl

@[simp] lemma counit_scalar (x : f.Push a (f p)) (r : K) :
    f.counit a p (r • x) = r • f.counit a p x := by
  obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj x
  rfl

end

@[implicit_reducible]
def pushAb (A : AbSh S) : AbSh T where
  stalk q := AddCommGrpCat.of (f.Push A.sheets q)
  sheets := f.pushSheets A.sheets
  additive := inferInstance

end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_IsPush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Detecting pushforwards

A map `u : f⁻¹B → A` exhibits `B` as `f_* A` iff its transpose is
bijective on stalks. Tests on chart sections, universal property, and
composition for this condition (`Geom.IsPush`). This file doesn't require
any additive structure; later used also for modules.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}

namespace Sheets.Hom

variable {A : X.pt → Type*} {B : X.pt → Type*} {D : X.pt → Type*}
  {a : Sheets A} {b : Sheets B} (g : a.Hom b)

lemma postcomp_injective (h : ∀ p, Injective (g p)) (d : Sheets D) :
    Injective (fun u : d.Hom a ↦ g.comp u) :=
  fun _ _ e ↦ Hom.ext <| funext fun p ↦ funext fun x ↦
    h p (congrArg (fun u : d.Hom b ↦ u p x) e)

lemma postcomp_bijective (h : ∀ p, Bijective (g p)) (d : Sheets D) :
    Bijective (fun u : d.Hom a ↦ g.comp u) := by
  have hi := fun p ↦ (h p).injective
  refine ⟨g.postcomp_injective hi d, fun u ↦ ?_⟩
  choose w hw using fun p x ↦ (h p).surjective (u p x)
  exact ⟨⟨w, fun _ _ hs ↦ g.map.reflect hi ((u.map hs).congr fun p x ↦
    (hw p _).symm)⟩, Hom.ext (funext fun p ↦ funext (hw p))⟩

end Sheets.Hom

namespace Geom

variable (f : Geom X Y)
  {A : X.pt → Type*} {B : Y.pt → Type*} {C : Z.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
  {D : Y.pt → Type*} {d : Sheets D}

/-- The morphism `u : f⁻¹ B → A` exhibits `B` as `f_* A`. -/
def IsPush (u : (f.pullSheets b).Hom a) : Prop :=
  ∀ q, Bijective (f.transpose u q)

lemma isPush_counit (a : Sheets A) : f.IsPush (f.counit a) := by
  intro q
  rw [transpose_counit]
  exact bijective_id

variable {f} {u : (f.pullSheets b).Hom a}

lemma IsPush.bijective (hu : f.IsPush u) (d : Sheets D) :
    Bijective (fun v : d.Hom b ↦ u.comp (f.pullHom v)) := by
  have he : (fun v : d.Hom b ↦ u.comp (f.pullHom v)) =
      (f.adj d a).symm ∘ (f.transpose u).comp := by
    funext v
    ext p x
    exact (f.counit_transpose u p (v _ x)).symm
  rw [he]
  exact (f.adj d a).symm.bijective.comp ((f.transpose u).postcomp_bijective hu d)

lemma IsPush.ext (hu : f.IsPush u) {v w : d.Hom b}
    (h : ∀ p x, u p (v (f p) x) = u p (w (f p) x)) : v = w :=
  (hu.bijective d).injective (Sheets.Hom.ext <| funext fun p ↦ funext (h p))

/-- Lift a morphism through an arbitrary model of the pushforward. -/
def IsPush.lift (hu : f.IsPush u) (w : (f.pullSheets d).Hom a) : d.Hom b :=
  ((hu.bijective d).surjective w).choose

lemma IsPush.lift_apply (hu : f.IsPush u) (w : (f.pullSheets d).Hom a)
    (p : X.pt) (x : D (f p)) :
    u p (hu.lift w (f p) x) = w p x :=
  congrArg (fun z : (f.pullSheets d).Hom a ↦ z p x)
    ((hu.bijective d).surjective w).choose_spec

lemma IsPush.ext₂ (hu : f.IsPush u)
    {E : Y.pt → Type*} {e : Sheets E} {v w : ∀ q, D q → E q → B q}
    (hv : d.Map₂ e b v) (hw : d.Map₂ e b w)
    (h : ∀ p x y, u p (v (f p) x y) = u p (w (f p) x y))
    (q : Y.pt) (x : D q) (y : E q) : v q x y = w q x y := by
  obtain ⟨U, z, s, rfl⟩ := d.exists_sec x
  obtain ⟨V, z, i, rfl, t, rfl⟩ := e.exists_sec_over z y
  have he : hv.post (s.res i) t = hw.post (s.res i) t := hu.ext (fun _ _ ↦ h _ _ _)
  exact congrArg (fun r : b.Sec V ↦ r q z) he

lemma IsPush.ext₀ (hu : f.IsPush u) {v w : ∀ q, B q}
    (hv : b.Global v) (hw : b.Global w)
    (h : ∀ p, u p (v (f p)) = u p (w (f p))) (q : Y.pt) : v q = w q := by
  have he : b.mkGlobal v hv = b.mkGlobal w hw := hu.ext (fun _ _ ↦ h _)
  exact congrArg (fun r : b.Sections ↦ r q ()) he


end Geom

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Restrict
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restriction of scalars for modules on a site

`σ.restrictMod M` is the restriction of scalars of `M` along
a ring map `σ`. We deliberately use ordinary (`semireducible`)
transparency: different module structures might be placed on the
same underlying sheaf. There is an explicit (identity on stalks)
semilinear map `σ.restrictMap M` to the original module.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {f : Geom X Y}
  {R R' : RingSh X} {S S' : RingSh Y}

namespace RingSh.Hom

variable (σ : R'.Hom R) (M : ModSh R)

/-- Restriction of scalars. -/
def restrictMod : ModSh R' where
  stalk := M
  instModule p := Module.compHom (M p) (σ p)
  sheets := M.sheets
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul h h' := M.good_smul (σ.good h) h'

def restrictStalk (p : X.pt) : σ.restrictMod M p ≃+ M p :=
  AddEquiv.refl _

variable {M} {M' : ModSh R}

def restrictModHom (u : M.Hom M') :
    (σ.restrictMod M).Hom (σ.restrictMod M') where
  stalk p := {
    toFun := u p
    map_add' := map_add (u p)
    map_smul' := fun r x ↦ map_smul (u p) (σ p r) (σ.restrictStalk M p x) }
  good := u.good

@[simp] lemma restrictStalk_restrictModHom (u : M.Hom M') (p : X.pt)
    (x : σ.restrictMod M p) :
    σ.restrictStalk M' p (σ.restrictModHom u p x) = u p (σ.restrictStalk M p x) := rfl

end RingSh.Hom

namespace ModSh.Map

variable {φ : RingSh.Map f S R} {M : ModSh R} {N : ModSh S}

abbrev toSheets (u : Map φ N M) : (f.pullSheets N.sheets).Hom M.sheets :=
  ⟨_, u.good⟩

end ModSh.Map

namespace RingSh.Map

abbrev toSheets (φ : Map f S R) : (f.pullSheets S.sheets).Hom R.sheets :=
  ⟨_, φ.good⟩

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct images of rings and modules

The direct image functor lifts to rings and modules. Rather than
working with a chosen model of direct image, it's often helpful to use
`ModSh.Map.IsPush` or `RingSh.Map.IsPush`, i.e. that the underlying sheaf
map exhibits the direct image. These have the expected universal property;
in particular, this gives the adjunction between pullback and pushforward
of modules along a morphism of ringed sites (pullback treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

variable {X : Site} {Y : Site} {Z : Site}
  {f : Geom X Y} {g : Geom Y Z}
  {R : RingSh X} {S : RingSh Y} {T : RingSh Z}

namespace RingSh.Map

def IsPush (φ : Map f S R) : Prop :=
  f.IsPush φ.toSheets

variable {φ : Map f S R}

lemma IsPush.toSheets (h : φ.IsPush) : f.IsPush φ.toSheets := h

variable {S' : RingSh Y}

def IsPush.lift (h : φ.IsPush) (χ : Map f S' R) : S'.Hom S :=
  let u := h.toSheets.lift χ.toSheets
  have hu : ∀ p x, φ p (u (f p) x) = χ p x := h.toSheets.lift_apply _
  { stalk q :=
      { toFun := u q
        map_zero' := h.toSheets.ext₀ (u.map.global S'.sheets.global_zero)
          S.sheets.global_zero (fun p ↦ by
            change φ p (u (f p) 0) = φ p 0
            rw [hu, map_zero, map_zero]) q
        map_one' := h.toSheets.ext₀ (u.map.global S'.sheets.global_one)
          S.sheets.global_one (fun p ↦ by
            change φ p (u (f p) 1) = φ p 1
            rw [hu, map_one, map_one]) q
        map_add' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x + y)) (w := fun q x y ↦ u q x + u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.add hy))
          (fun _ _ _ hx hy ↦ (u.map hx).add (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x + y)) = φ p (u (f p) x + u (f p) y)
            rw [hu, map_add, map_add, hu, hu]) q
        map_mul' := h.toSheets.ext₂ (d := S'.sheets) (e := S'.sheets)
          (v := fun q x y ↦ u q (x * y)) (w := fun q x y ↦ u q x * u q y)
          (fun _ _ _ hx hy ↦ u.map (hx.mul hy))
          (fun _ _ _ hx hy ↦ (u.map hx).mul (u.map hy)) (fun p x y ↦ by
            change φ p (u (f p) (x * y)) = φ p (u (f p) x * u (f p) y)
            rw [hu, map_mul, map_mul, hu, hu]) q }
    good := u.map }

lemma IsPush.lift_apply (h : φ.IsPush) (χ : Map f S' R) (p : X.pt) (x : S' (f p)) :
    φ p (h.lift χ (f p) x) = χ p x :=
  h.toSheets.lift_apply _ _ _

end RingSh.Map

variable {φ : RingSh.Map f S R} {ψ : RingSh.Map g T S}
  {M : ModSh R} {N : ModSh S} {P : ModSh T}

namespace ModSh.Map

/-- `u` exhibits `N` as the direct image of `M`. -/
def IsPush (u : Map φ N M) : Prop :=
  f.IsPush u.toSheets

variable {u : Map φ N M}

lemma IsPush.toSheets (h : u.IsPush) : f.IsPush u.toSheets := h

lemma IsPush.ext_hom (h : u.IsPush) {N' : ModSh S} {v v' : N'.Hom N}
    (he : ∀ p x, u p (v (f p) x) = u p (v' (f p) x)) : v = v' := by
  have : v.toSheets = v'.toSheets := h.toSheets.ext he
  ext p x
  exact congrArg (fun z : N'.sheets.Hom N.sheets ↦ z p x) this

section

variable {S' : RingSh Y} {χ : RingSh.Map f S' R} {N' : ModSh S'}
  (h : u.IsPush) (v : Map χ N' M)

lemma IsPush.lift_add (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ x y, w q (x + y) = w q x + w q y := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := N'.sheets) (e := N'.sheets)
    (v := fun q x y ↦ w q (x + y)) (w := fun q x y ↦ w q x + w q y)
    (fun _ _ _ hx hy ↦ w.map (hx.add hy))
    (fun _ _ _ hx hy ↦ (w.map hx).add (w.map hy)) (fun p x y ↦ by
      change u p (w (f p) (x + y)) = u p (w (f p) x + w (f p) y)
      rw [hw, map_add, map_add, hw, hw]) q

lemma IsPush.lift_smul (τ : S'.Hom S) (he : ∀ p r, χ p r = φ p (τ (f p) r))
    (q : Y.pt) :
    let w := h.toSheets.lift v.toSheets
    ∀ r x, w q (r • x) = τ q r • w q x := by
  intro w
  have hw : ∀ p x, u p (w (f p) x) = v p x := h.toSheets.lift_apply _
  exact h.toSheets.ext₂ (d := S'.sheets) (e := N'.sheets)
    (v := fun q r x ↦ w q (r • x)) (w := fun q r x ↦ τ q r • w q x)
    (fun _ _ _ hr hx ↦ w.map (hr.smul hx))
    (fun _ _ _ hr hx ↦ N.good_smul (τ.good hr) (w.map hx)) (fun p r x ↦ by
      change u p (w (f p) (r • x)) = u p (τ (f p) r • w (f p) x)
      rw [hw, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, hw, he]) q

end

variable {N' : ModSh S}

/-- Universal property. -/
def IsPush.lift (h : u.IsPush) (w : Map φ N' M) : N'.Hom N where
  stalk q := {
    toFun := h.toSheets.lift w.toSheets q
    map_add' := h.lift_add w q
    map_smul' := h.lift_smul w (RingSh.Hom.id S) (fun _ _ ↦ rfl) q }
  good := (h.toSheets.lift w.toSheets).map

lemma IsPush.lift_apply (h : u.IsPush) (w : Map φ N' M) (p : X.pt) (x : N' (f p)) :
    u p (h.lift w (f p) x) = w p x :=
  h.toSheets.lift_apply _ _ _

end ModSh.Map

/-! ## Construction -/

namespace Geom

variable (f)
  {V : Y.Obj} {q : Y.pt}

namespace PushStructure

lemma mul (R : RingSh X) :
    R.sheets.Map₂ R.sheets R.sheets (fun _ ↦ (· * ·)) :=
  fun _ _ _ ↦ R.good_mul

local instance instMulPushStalkSheets : Mul (f.Push R.sheets q) :=
  ⟨f.pushOp₂ (mul R) q⟩

local instance instOnePushStalkSheets : One (f.Push R.sheets q) :=
  ⟨f.pushGlobal R.sheets.global_one q ()⟩

lemma pushGerm_mul (x : Y.ptOver V q) (s t : R.Over (f.over V)) :
    f.pushGerm x (s * t) = f.pushGerm x s * f.pushGerm x t :=
  (f.pushOp₂_germ (mul R) x s t).symm

lemma pushGerm_one (R : RingSh X) (x : Y.ptOver V q) :
    f.pushGerm (a := R.sheets) x 1 = 1 :=
  (f.pushGlobal_app R.sheets.global_one x).symm

local instance pushCommRing : CommRing (f.Push R.sheets q) where
  __ := (inferInstance : AddCommGroup (f.Push R.sheets q))

  mul_assoc a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨_, _, _, _, rfl, rfl⟩ := f.pushGerm_surj₂ a b
    rw [← pushGerm_mul, ← pushGerm_mul, mul_comm]
  one_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, one_mul]
  mul_one a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_mul, mul_one]
  zero_mul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, zero_mul]
  mul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_mul, mul_zero]
  left_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, mul_add]
  right_distrib a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_mul, ← pushGerm_add, add_mul]

lemma smul (M : ModSh R) :
    R.sheets.Map₂ M.sheets M.sheets (fun _ ↦ (· • ·)) :=
  fun _ _ _ ↦ M.good_smul

local instance instSMulPushStalkSheetsStalkSheets : SMul (f.Push R.sheets q) (f.Push M.sheets q) :=
  ⟨f.pushOp₂ (smul M) q⟩

lemma pushGerm_smul (x : Y.ptOver V q) (s : R.Over (f.over V))
    (t : M.Over (f.over V)) :
    f.pushGerm x (s • t) = f.pushGerm x s • f.pushGerm x t :=
  (f.pushOp₂_germ (smul M) x s t).symm

local instance pushModule : Module (f.Push R.sheets q) (f.Push M.sheets q) where
  mul_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_mul, mul_smul]
  one_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← pushGerm_one f R x, ← pushGerm_smul, one_smul]
  smul_add a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, smul_add]
  add_smul a b c := by
    obtain ⟨_, _, _, _, _, rfl, rfl, rfl⟩ := f.pushGerm_surj₃ a b c
    simp only [← pushGerm_smul, ← pushGerm_add, add_smul]
  smul_zero a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, smul_zero]
  zero_smul a := by
    obtain ⟨_, x, _, rfl⟩ := f.pushGerm_surj a
    rw [← f.pushGerm_zero x, ← pushGerm_smul, zero_smul, pushGerm_zero]

end PushStructure

open PushStructure

/-- Direct image as ring. -/
def pushRing (R : RingSh X) : RingSh Y where
  stalk := f.Push R.sheets
  instCommRing _ := pushCommRing f
  sheets := f.pushSheets R.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_one := (f.pushGlobal R.sheets.global_one).isGlobal _
  good_mul := fun h ↦ f.map_pushOp₂ (mul R) h

/-- Direct image as module over `f.pushRing R`. -/
def pushMod (M : ModSh R) : ModSh (f.pushRing R) where
  stalk := f.Push M.sheets
  instModule _ := pushModule f
  sheets := f.pushSheets M.sheets
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul := fun h ↦ f.map_pushOp₂ (smul M) h

def counitRing (R : RingSh X) : RingSh.Map f (f.pushRing R) R where
  stalk p := {
    toFun := f.counit R.sheets p
    map_zero' := f.counit_zero p
    map_add' := f.counit_add
    map_one' := by
      obtain ⟨V, ⟨x⟩⟩ := Y.inhabited (f p)
      exact congrArg (f.counit R.sheets p) (pushGerm_one f R x).symm
    map_mul' := f.counit_pushOp₂ (mul R) }
  good := (f.counit _).map

lemma isPush_counitRing (R : RingSh X) : (f.counitRing R).IsPush :=
  f.isPush_counit _

def counitMod (M : ModSh R) : ModSh.Map (f.counitRing R) (f.pushMod M) M where
  stalk p := {
    toFun := f.counit M.sheets p
    map_add' := f.counit_add
    map_smul' := f.counit_pushOp₂ (smul M) }
  good := (f.counit _).map

end Geom

namespace RingSh.Map

variable (φ)

/-- Adjunct ring map. -/
def transpose : S.Hom (f.pushRing R) :=
  (f.isPush_counitRing R).lift φ

lemma counitRing_transpose (p : X.pt) (x : S (f p)) :
    f.counitRing R p (φ.transpose (f p) x) = φ p x :=
  (f.isPush_counitRing R).lift_apply φ p x

/-- Direct image of a module. -/
def pushMod (M : ModSh R) : ModSh S :=
  φ.transpose.restrictMod (f.pushMod M)

def counitMod (M : ModSh R) : ModSh.Map φ (φ.pushMod M) M where
  stalk p := {
    toFun := f.counitMod M p
    map_add' := map_add (f.counitMod M p)
    map_smul' := fun r z ↦ by
      let z' : f.pushMod M (f p) := z
      change f.counitMod M p (φ.transpose (f p) r • z') = φ p r • f.counitMod M p z'
      rw [LinearMap.map_smulₛₗ, counitRing_transpose] }
  good := (f.counitMod M).good

lemma isPush_counitMod (M : ModSh R) : (φ.counitMod M).IsPush :=
  f.isPush_counit _

def pushHom {M' : ModSh R} (v : M.Hom M') :
    (φ.pushMod M).Hom (φ.pushMod M') :=
  (φ.isPush_counitMod M').lift ((φ.counitMod M).postcomp v)

lemma counitMod_pushHom {M' : ModSh R} (v : M.Hom M') (p : X.pt)
    (z : φ.pushMod M (f p)) :
    φ.counitMod M' p (φ.pushHom v (f p) z) = v p (φ.counitMod M p z) :=
  (φ.isPush_counitMod M').lift_apply _ _ _

lemma pushHom_id (M : ModSh R) : φ.pushHom (ModSh.Hom.id M) = ModSh.Hom.id _ :=
  (φ.isPush_counitMod M).ext_hom (φ.counitMod_pushHom _)

lemma pushHom_comp {M' : ModSh R} {M'' : ModSh R}
    (v : M'.Hom M'') (w : M.Hom M') :
    φ.pushHom (v.comp w) = (φ.pushHom v).comp (φ.pushHom w) :=
  (φ.isPush_counitMod M'').ext_hom (by simp [counitMod_pushHom])

end RingSh.Map

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Point_ExtGeom
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric points over fields

If `X` locally finite type over field `k`, then points over
any alg closed extension `K` surject onto closed points, so are
dense. If `X` reduced, morphisms to separated targets are determined
by their action on geometric points.
-/

section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} {k K : Type u} [Field k] [Field K]

namespace Scheme.Hom

variable [IsAlgClosed K]

set_option maxHeartbeats 800000 in
lemma exists_geom_of_locallyClosed (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (i : (Sp k).pt K) {U : Set X} (hne : U.Nonempty) (hc : IsLocallyClosed U) :
    ∃ p : π.fiberPt i, p.val.support ∈ U := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd π i.hom)
  have h : ((pullback.fst π i.hom) ⁻¹' U).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have : x ∈ Set.range (pullback.fst π i.hom) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint K, Subsingleton.elim ..⟩
    obtain ⟨y,rfl⟩ := this
    exact ⟨y,hx⟩
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints h (hc.preimage (continuous _))
  refine ⟨⟨⟨pointOfClosedPoint (pullback.snd π i.hom) y hy' ≫ pullback.fst ..⟩,
    Scheme.pt.ext ?_⟩, ?_⟩
  · change (_ ≫ _) ≫ _ = _
    erw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · change (_ ≫ _ : Sp K ⟶ X) (IsLocalRing.closedPoint K) ∈ U
    erw [comp_apply, pointOfClosedPoint_apply]
    exact hy

end Scheme.Hom

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

namespace Isomorphic

theorem trans {N} (h : L.Isomorphic M) (h' : M.Isomorphic N) :
    L.Isomorphic N := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v * u, by rw [map_mul, mul_assoc]⟩

end Isomorphic

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Scheme_Sheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

variable {X}

variable {Y Z : Scheme.{0}}

variable (X)

lemma secEquiv_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(X, U)) :
    X.secEquiv V (X.presheaf.map i.op s) = (X.secEquiv U s).res i := by
  ext x hx
  exact X.germOs_res i x hx.down s

variable {X}

lemma Hom.secEquiv_app (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    X.secEquiv (f ⁻¹ᵁ U) (f.app U s) = f.map𝒪.app U (Y.secEquiv U s) := by
  ext x hx
  exact (f.mapOs_germOs U x hx.down s).symm

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Proj_VeryAmple
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Very ampleness criterion using generators of affine section rings

Also: immersion if immersion locally around each point in the image.
Tensor products and powers of very ample line bundles.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X S : Scheme.{0}} {L : X.Line} {f : X ⟶ S}

/-- "The ratios with denominator s give a closed embedding on U=D(s)".
Sufficient, not necessary. -/
def EmbedsChart (L : X.Line) (f : X ⟶ S) (s : X.Raw) : Prop :=
  ∃ U : X.Opens, X.unitOpen s = U ∧ IsAffineOpen U ∧
    ∃ B : Finset Γ(X, U), f.SectionGenerators U B ∧
    ∀ b ∈ B, ∃ t : X.Raw, L.Reg t ∧ ∀ x, ∀ hx : x ∈ U, s x * X.germOs U x hx b = t x

/-! ## Segre -/

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingTangent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two descriptions of relative tangent vectors

Lifts to dual numbers, and the dual of the module of differentials
at the given point. Consequences including finite dimensionality and
compatibility with field extension in the essentially finite type case.
-/

section
noncomputable section

open Function

variable {R A k ℓ : Type*} [CommRing R] [CommRing A] [CommRing k] [CommRing ℓ]

open scoped KaehlerDifferential TensorProduct

namespace RingHom.Tangent

section Kaehler

variable [Algebra R A] [Algebra A k]

variable (R A k) in
/-- A tangent vector pairs with differentials. -/
def cotangentEquiv :
    (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) := by
  letI : Algebra R k := ((algebraMap A k).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A k := .of_algebraMap_eq' rfl
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := k)
  let e' : (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] Derivation R A k :=
    { e with
      map_smul' := fun c D ↦ Derivation.ext fun a ↦ rfl }
  exact e'.trans (derivationEquiv R A k).symm

lemma cotangentEquiv_apply (φ : Ω[A⁄R] →ₗ[A] k) (a : A) :
    cotangentEquiv R A k φ a = φ (KaehlerDifferential.D R A a) := rfl

variable (R A k) in
/-- Tangent vectors are dual to the fiber of the module of differentials. -/
def dualEquiv :
    Module.Dual k (k ⊗[A] Ω[A⁄R]) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) :=
  (LinearMap.liftBaseChangeEquiv k).symm.trans (cotangentEquiv R A k)

end Kaehler

end RingHom.Tangent
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_RingCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

namespace RingHom
open Module

section Algebra

variable [Algebra R A]

lemma criteria :
    ((algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1) ∧
    ((algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤) := by
  let P := MvPolynomial ι R
  let g : P →ₐ[R] A := MvPolynomial.aeval z
  let := g.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' g.comp_algebraMap.symm
  let b := (mvPolynomialBasis R ι).baseChange A
  have hb (i : ι) : mapBaseChange R P A (b i) = D R A (z i) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
    congr 1
    exact MvPolynomial.aeval_X _ _
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have : Algebra.FormallySmooth R A := formallySmooth_algebraMap.mp h.formallySmooth
    obtain ⟨l, hl⟩ := (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mp h
    refine ⟨this, b.repr.toLinearMap ∘ₗ l, fun i => ?_⟩
    rw [← hb, LinearMap.comp_apply, ← LinearMap.comp_apply l, hl]
    exact b.repr_self i
  · rintro ⟨_, l, hl⟩
    apply (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mpr
    refine ⟨b.repr.symm.toLinearMap ∘ₗ l, b.ext fun i => ?_⟩
    simp [hb, hl]
  · refine (Algebra.formallyUnramified_iff_surjective_mapBaseChange R P A).trans ?_
    rw [← show mapBaseChange R P A ∘ b = D R A ∘ z from funext hb,
      Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      LinearMap.range_eq_top]

lemma formalCoord_iff :
    (algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1 :=
  criteria.1

lemma unramCoord_iff :
    (algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤ :=
  criteria.2

lemma FormalCoord.exists_linearMap (h : (algebraMap R A).FormalCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] (v : ι → M) :
    ∃ l : Ω[A⁄R] →ₗ[A] M, ∀ i, l (D R A (z i)) = v i := by
  obtain ⟨_, l, hl⟩ := formalCoord_iff.mp h
  exact ⟨Finsupp.linearCombination A v ∘ₗ l, by simp [hl]⟩

lemma FormalCoord.linearIndependent (h : (algebraMap R A).FormalCoord z) :
    LinearIndependent A (D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := A))
  exact .of_comp l (by
    rw [show l ∘ D R A ∘ z = _ from funext hl]
    exact Basis.linearIndependent _)

def FormalChart.basis (h : (algebraMap R A).FormalChart z) :
    Basis ι A Ω[A⁄R] :=
  .mk h.formalCoord.linearIndependent (unramCoord_iff.mp h.unramCoord).ge

lemma FormalChart.of_basis (hf : Algebra.FormallySmooth R A)
    (b : Basis ι A Ω[A⁄R]) (hb : ∀ i, b i = D R A (z i)) :
    (algebraMap R A).FormalChart z := by
  rw [formalChart_iff, formalCoord_iff, unramCoord_iff,
    ← show ⇑b = D R A ∘ z from funext hb]
  exact ⟨⟨hf, b.repr.toLinearMap, by simp [← hb]⟩, b.span_eq⟩

end Algebra

section

variable [Nontrivial A]

lemma FormalChart.rdim_eq (h : f.FormalChart z) : f.rdim = Nat.card ι := by
  let := f.toAlgebra
  exact finrank_eq_nat_card_basis (FormalChart.basis (R := R) h)

lemma FormalCoord.injective (h : f.FormalCoord z) : Injective z := by
  let := f.toAlgebra
  exact (FormalCoord.linearIndependent (R := R) h).injective.of_comp

lemma FormalCoord.finite (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    _root_.Finite ι := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  exact (FormalCoord.linearIndependent (R := R) h).finite

lemma FormalCoord.card_le (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    Nat.card ι ≤ f.rdim := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  have := h.finite ft
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact (FormalCoord.linearIndependent (R := R) h).fintype_card_le_finrank

end

lemma unramCoord_id (f : R →+* A) : f.UnramCoord (@_root_.id A) :=
  UnramCoord.of_ext fun _ _ _ _ _ _ _ _ _ he => RingHom.ext he

section Local

variable [IsLocalRing A]

open IsLocalRing
local notation "k" => ResidueField A

lemma FormalCoord.of_linearIndependent [Algebra R A] [Algebra.EssFiniteType R A]
    (hf : Algebra.FormallySmooth R A)
    (li : LinearIndependent k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z)) :
    (algebraMap R A).FormalCoord z := by
  have := li.finite
  have : Free A Ω[A⁄R] := free_of_flat_of_isLocalRing
  let p := Finsupp.linearCombination A (D R A ∘ z)
  let b := (Finsupp.basisSingleOne (R := A) (ι := ι)).baseChange k
  have he : (p.baseChange k).comp b.repr.symm.toLinearMap =
      Finsupp.linearCombination k (TensorProduct.mk A k Ω[A⁄R] 1 ∘ D R A ∘ z) := by
    ext i
    simp [b, p]
  have hi : Injective (p.baseChange k) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, ← he] at li
    intro x y h
    obtain ⟨x,rfl⟩ := b.repr.symm.surjective x
    obtain ⟨y,rfl⟩ := b.repr.symm.surjective y
    exact congrArg _ (li h)
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective p).mpr hi
  rw [formalCoord_iff]
  refine ⟨hf, l, fun i => ?_⟩
  simpa [p] using LinearMap.congr_fun hl (Finsupp.single i 1)

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Test independence by individual dual vectors over any residue extension. -/
lemma FormalCoord.of_dual [DecidableEq ι] (hf : Algebra.FormallySmooth R A)
    (h : ∀ i, ∃ l : Ω[A⁄R] →ₗ[A] K, ∀ j, l (D R A (z j)) = if j = i then 1 else 0) :
    (algebraMap R A).FormalCoord z := by
  let := (ResidueField.lift (algebraMap A K)).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun _ => rfl
  apply of_linearIndependent hf
  rw [linearIndependent_iff']
  intro t w e i hi
  obtain ⟨l, hl⟩ := h i
  apply (algebraMap k K).injective
  simpa [hl, ite_smul, smul_ite, Algebra.smul_def, hi] using congrArg (l.liftBaseChange k) e

lemma FormalCoord.of_linearMap [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (hf : Algebra.FormallySmooth R A)
    (h : ∀ v : ι → S, ∃ l : Ω[A⁄R] →ₗ[A] S, ∀ i, l (D R A (z i)) = v i) :
    (algebraMap R A).FormalCoord z := by
  classical
  have : IsLocalHom (algebraMap A (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq A S]
    change IsLocalHom ((residue S).comp _)
    infer_instance
  refine of_dual (K := ResidueField S) hf fun i => ?_
  obtain ⟨l, hl⟩ := h (fun j => if j = i then 1 else 0)
  exact ⟨(IsScalarTower.toAlgHom A S (ResidueField S)).toLinearMap.comp l,
    fun j => by simp [hl, apply_ite]⟩

lemma UnramCoord.of_linearMap
    (h : ∀ l : Ω[A⁄R] →ₗ[A] K, (∀ i, l (D R A (z i)) = 0) → l = 0) :
    (algebraMap R A).UnramCoord z :=
  unramCoord_iff.mpr (span_eq_top_of_dual_field (v := D R A ∘ z) h)

end Local

end RingHom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_SNCBasic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma sncAt_empty [IsEmpty ι] : f.SNCAt x D ↔ f.SmoothAt x :=
  ⟨SNCAt.smoothAt, fun h ↦
    ⟨inferInstance, isEmptyElim, isEmptyElim, coord_empty.mpr h, isEmptyElim⟩⟩

lemma snc_empty [IsEmpty ι] : f.SNC D ↔ Smooth f := by
  simp only [snc_iff, sncAt_empty, smooth_iff_forall_smoothAt]

variable {E : κ → X.IdealSheafData}

lemma SNCAt.of_stalk_eq [Finite κ] (h : f.SNCAt x D)
    (fg : ∀ i : active x E, FGAt x (E i).stalk)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, (E i).stalk x = (D (e i)).stalk x) :
    f.SNCAt x E := by
  obtain ⟨z, hc, hz⟩ := h.coord
  have ha (i : active x E) : x ∈ (D (e i)).support := by
    rw [mem_support_iff_stalk_ne_top, ← heq, ← mem_support_iff_stalk_ne_top]
    exact i.property
  exact of_coord fg hc (e := fun i ↦ ⟨_, ha i⟩)
    (fun _ _ hij ↦ he (congrArg Subtype.val hij)) fun i ↦ (heq i).trans (hz ⟨_, ha i⟩)

lemma SNCAt.of_eventually_eq [Finite κ] (h : f.SNCAt x D)
    {e : active x E → ι} (he : Function.Injective e)
    (heq : ∀ i : active x E, ∀ᶠ y in 𝓝 x, (E i).stalk y = (D (e i)).stalk y) :
    f.SNCAt x E :=
  h.of_stalk_eq (fun i ↦ (h.fgAt _).congr ((heq i).mono fun _ ↦ Eq.symm))
    he fun i ↦ (heq i).self_of_nhds

lemma SNCAt.restrict (h : f.SNCAt x D) {e : κ → ι} (he : Function.Injective e) :
    f.SNCAt x (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact h.of_eventually_eq (he.comp Subtype.val_injective) fun _ ↦ .of_forall fun _ ↦ rfl

lemma SNC.restrict (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SNC (D ∘ e) := by
  have := h.finite
  have := Finite.of_injective _ he
  exact snc_iff.mpr fun x ↦ (h.sncAt x).restrict he

variable {g : S ⟶ T}

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

/-- Active labels for the pullback family. -/
def activeComap (i : Y ⟶ X) (y : Y) (D : ι → X.IdealSheafData) :
    active y (fun k ↦ (D k).comap i) ≃ active (i y) D :=
  Equiv.subtypeEquivRight fun k ↦ by rw [support_comap]; rfl

lemma fg_comap {I : X.IdealSheafData} (h : FGAt (i y) I.stalk) :
    FGAt y (I.comap i).stalk :=
  (h.comap i y).congr (.of_forall fun _ ↦ (stalk_comap ..).symm)

lemma SNCAt.comap_of_coord (h : f.SNCAt (i y) D)
    (hc : ∀ z : active (i y) D → X.Os (i y),
      f.Coord (i y) z → p.Coord y (i.mapOs y ∘ z)) :
    p.SNCAt y (fun k ↦ (D k).comap i) := by
  have := h.finite
  obtain ⟨z, hz, ez⟩ := h.coord
  refine of_coord (fun k ↦ fg_comap (h.fgAt k)) (hc z hz)
    (activeComap i y D).injective fun k ↦ ?_
  have hk : (D k).stalk (i y) = _ := ez (activeComap i y D k)
  rw [stalk_comap, hk, Ideal.map_span, Set.image_singleton]
  rfl

lemma SNCAt.precomp (h : f.SNCAt (i y) D) (hi : i.SmoothAt y) :
    (i ≫ f).SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.precomp hi

lemma SNC.precomp (h : f.SNC D) (i : Y ⟶ X) [Smooth i] :
    (i ≫ f).SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).precomp (i.smoothAt y)

variable {j : T ⟶ S}

section Cartier

open MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] {a : R →+* A} {z : ι → A}

lemma SNCAt.principal (h : f.SNCAt x D) (k : ι) :
    PrincipalCartier ((D k).stalk x) := by
  by_cases hk : (D k).stalk x = ⊤
  · exact hk.symm ▸ PrincipalCartier.top
  · let i : active x D := ⟨k, (mem_support_iff_stalk_ne_top _).mpr hk⟩
    obtain ⟨w, hw, ew⟩ := h.coord
    exact ⟨w i, hw.mem_nonZeroDivisors i, ew i⟩

lemma SNC.isCartier (h : f.SNC D) (k : ι) : (D k).IsCartier :=
  ⟨h.fg k, fun x ↦ (h.sncAt x).principal k⟩

end Cartier

variable {B : κ → S.IdealSheafData}

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma faithfullyFlat_mapOs (f : X ⟶ S) [Flat f] (x : X) :
    (f.mapOs x).FaithfullyFlat := by
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (S.Os (f x)) (X.Os x) := Flat.stalkMap _ _
  have : IsLocalHom (algebraMap (S.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.mapOs x))
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

lemma bijective_mapOs_flat (f : X ⟶ S) [Flat f] [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ⟨(f.faithfullyFlat_mapOs x).injective, SurjectiveOnStalks.stalkMap_surjective f x⟩

end spread

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

section
noncomputable section

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B} {ι κ : Type*} {z : ι → A} {t : κ → A}

section Coord

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom g]

open IsLocalRing

omit [IsLocalHom g] in
lemma UnramCoord.ker_eq_of_quotient
    (h : f.UnramCoord (Sum.elim z t)) (hb : (g.comp f).FormalCoord (g ∘ z))
    (hg : Function.Surjective g) (fg : (ker g).FG) (ht : ∀ i, t i ∈ ker g) :
    ker g = Ideal.span (Set.range t) := by
  let J := Ideal.span (Set.range t)
  have hj : J ≤ ker g := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ht i)
  let K := J ⊔ ker g * ker g
  let p := Ideal.Quotient.mk K
  have hK : K ≤ ker g := sup_le hj Ideal.mul_le_left
  let q := Ideal.Quotient.lift K g hK
  have e : q.comp p = g := rfl
  have nil : IsNilpotent (ker q) := by
    refine ⟨2, ?_⟩
    have eq : ker q = (ker g).map p := by
      exact (Ideal.map_comap_of_surjective p Ideal.Quotient.mk_surjective (ker q)).symm
    change _ = (⊥ : Ideal _)
    rw [eq, pow_two, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  obtain ⟨b, hp, he, hz⟩ := hb.lift (Ideal.Quotient.lift_surjective_of_surjective _ _ hg)
    nil (a := RingHom.id B) (r := p.comp f) rfl (p ∘ z) (fun _ => rfl)
  have eq : b.comp g = p := by
    refine h.ext nil (by rw [← RingHom.comp_assoc, hp, e]; rfl)
      (by rw [RingHom.comp_assoc, he]) (Sum.rec hz fun i => ?_)
    change b (g (t i)) = p (t i)
    rw [mem_ker.mp (ht i), map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J ≤ K from le_sup_left) (Ideal.subset_span ⟨i, rfl⟩))).symm
  have hk : ker g ≤ K := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p a = 0
    rw [← eq, RingHom.comp_apply, mem_ker.mp ha, map_zero]
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot fg ?_ hk) hj
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  exact le_maximalIdeal (ker_ne_top g)

end Coord
end RingHom

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma forall_fpAt_iff_affine {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (∀ x ∈ V, f.FPAt x) ↔ (f.appLE U V e).hom.FinitePresentation := by
  rw [← Sp.fp_map_iff, fp_iff_forall_fpAt]
  constructor
  · intro h x
    apply FPAt.of_comp (g := hU.fromSpec) _ (fpAt ..)
    rw [show Sp.map (f.appLE U V e).hom ≫ hU.fromSpec = hV.fromSpec ≫ f from
      hU.SpecMap_appLE_fromSpec f hV e]
    exact (fpAt ..).comp (h _ (hV.range_fromSpec.le (Set.mem_range_self x)))
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    apply FPAt.of_open
    rw [← hU.SpecMap_appLE_fromSpec f hV e]
    exact (h y).comp (fpAt ..)

lemma fp_iff_fg_ker_affine (U : X.affineOpens) :
    (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.ker.ideal U).FG := by
  have e : (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.appLE U.1 _ le_rfl).hom.FinitePresentation :=
    forall_fpAt_iff_affine U.2 (U.2.preimage i) le_rfl
  rw [e, i.ker_apply, appLE_eq_app]
  exact fp_iff_fg _ (i.app_surjective _ U.2)

lemma fp_iff_fg_ker : LocallyOfFinitePresentation i ↔ i.ker.FG := by
  rw [fp_iff_forall_fpAt]
  refine ⟨fun h U => (fp_iff_fg_ker_affine U).mp fun z _ => h z, fun h z => ?_⟩
  obtain ⟨U,hz⟩ := exists_mem_affine (i z)
  exact (fp_iff_fg_ker_affine U).mpr (h U) z hz

lemma fpAt_iff_fgAt_ker {z : Z} : i.FPAt z ↔ FGAt (i z) i.ker.stalk := by
  constructor
  · intro h
    have he := h.eventually
    rw [i.isClosedEmbedding.isInducing.nhds_eq_comap, Filter.eventually_comap] at he
    obtain ⟨U,hz,hu⟩ := refine_affine he
    exact (fg_ideal_iff U).mp ((fp_iff_fg_ker_affine U).mp fun z hz => hu _ hz z rfl) _ hz
  · intro h
    obtain ⟨U,hz,hu⟩ := refine_affine h.eventually
    exact (fp_iff_fg_ker_affine U).mpr ((fg_ideal_iff U).mpr hu) z hz

end FP
end Hom

lemma IdealSheafData.fg_iff_fp (I : X.IdealSheafData) :
    I.FG ↔ LocallyOfFinitePresentation I.subschemeι := by
  rw [Hom.fp_iff_fg_ker, I.ker_subschemeι]

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_Diagram
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instSub _root_.OAI.NumberTheory.Transcendence.Cx.NatX.instZero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.instScalarProd _root_.OAI.NumberTheory.Transcendence.Cx.instScalarShift _root_.OAI.NumberTheory.Transcendence.Cx.moduleH _root_.OAI.NumberTheory.Transcendence.Cx.moduleHComm _root_.OAI.NumberTheory.Transcendence.Cx.pi.instScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.Cx.Cycle.smul _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.HSemilinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.fSemilinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.NatX.add_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.id_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.ofNatTrans_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.of_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cx.NatX.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.toNatTrans_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.to_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cx.NatX.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.HLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_cl _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.H_reindexH_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.cycle _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.fLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_left _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.f_reindex_right _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindexH_H _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.reindex_f _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_shiftLeft _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.flip_flip _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.PairingF.whisker_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.Tower.horAux_zero _root_.OAI.NumberTheory.Transcendence.Cx.Tower.linear_d _root_.OAI.NumberTheory.Transcendence.Cx.bdry_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cl_smul _root_.OAI.NumberTheory.Transcendence.Cx.cycle_reindex _root_.OAI.NumberTheory.Transcendence.Cx.dLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.d_reindex _root_.OAI.NumberTheory.Transcendence.Cx.d_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.linear_map _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftAdd_inv _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_hom _root_.OAI.NumberTheory.Transcendence.Cx.linear_shiftZero_inv _root_.OAI.NumberTheory.Transcendence.Cx.pi.HEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.cycle_eval _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_d _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_mk _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_reindex _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_smul _root_.OAI.NumberTheory.Transcendence.Cx.pi.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.pi.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.prod.cycle_snd _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₁ _root_.OAI.NumberTheory.Transcendence.Cx.prod.linear_π₂ _root_.OAI.NumberTheory.Transcendence.Cx.prod.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.reindexH_smul _root_.OAI.NumberTheory.Transcendence.Cx.reindex_d _root_.OAI.NumberTheory.Transcendence.Cx.reindex_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.reindex_refl _root_.OAI.NumberTheory.Transcendence.Cx.reindex_reindex _root_.OAI.NumberTheory.Transcendence.Cx.reindex_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_smul _root_.OAI.NumberTheory.Transcendence.Cx.shift.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_d _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.shift.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.bdry _root_.OAI.NumberTheory.Transcendence.Cx.single.cycle _root_.OAI.NumberTheory.Transcendence.Cx.single.d _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.mk_val _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mk' _root_.OAI.NumberTheory.Transcendence.Cx.single.val_mul _root_.OAI.NumberTheory.Transcendence.Cx.single.val_pairing _root_.OAI.NumberTheory.Transcendence.Cx.single.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.single.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.smulEnd_apply _root_.OAI.NumberTheory.Transcendence.Cx.smulMap_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.smulMap_f_apply _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diagrams of sites, with coefficient systems

Package (J)-diagrams of sites, coefficient systems on them (`CxSh` on
each site, with arrows **backwards** along the site maps), and maps between
these. No cartesianness conditions.

* `Sites J`, arrows natural in (J) called `Map`.
* `Coeffs S` on fixed `S : Sites J`. Two kinds of arrows:
  * `Coeffs.Arrow A B` over an arbitrary geometric map **from B's
    diagram to A's diagram**, just consisting of `CxSh.Arrow`s
    satisfying naturality.
  * `Coeffs.Hom A B` when both live over `S`, for vertical arrows,
    i.e. those covering the identity.
* Composition `g.comp f` = first `f`, then `g`.
* All allow restriction along `I ⥤ J`, by `pre`.
* Constant coefficients.
-/

section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe u v

/-- A diagram of sites. -/
structure Sites (J : Type*) [Category* J] where
  obj : J → Site.{u}
  map {i j : J} (f : i ⟶ j) : Geom (obj i) (obj j)
  map_id (i) : map (𝟙 i) = .id _
  map_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    map (f ≫ g) = (map g).comp (map f)

variable {J I : Type*} [Category* J] [Category* I]

namespace Sites

attribute [simp] map_id

@[ext]
structure Map (S : Sites J) (T : Sites J) where
  app (i) : Geom (S.obj i) (T.obj i)
  naturality {i j} (f : i ⟶ j) :
    (T.map f).comp (app i) = (app j).comp (S.map f)

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

namespace Map

def id (S : Sites J) : S.Map S where
  app _ := .id _
  naturality _ := by simp

def comp (β : T.Map R) (α : S.Map T) : S.Map R where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← Geom.comp_assoc, β.naturality, Geom.comp_assoc, α.naturality, ← Geom.comp_assoc]

@[simp] lemma id_app (i) : (id S).app i = .id _ := rfl

@[simp] lemma comp_app (β : T.Map R) (α : S.Map T) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_comp (α : S.Map T) : (id T).comp α = α := by ext i; simp

@[simp] lemma comp_id (α : S.Map T) : α.comp (id S) = α := by ext i; simp

end Map

/-- Restriction of diagrams. -/
@[implicit_reducible]
def pre (S : Sites J) (F : I ⥤ J) : Sites I where
  obj i := S.obj (F.obj i)
  map f := S.map (F.map f)
  map_id _ := by rw [F.map_id, S.map_id]
  map_comp _ _ := by rw [F.map_comp, S.map_comp]

@[implicit_reducible]
def Map.pre (α : S.Map T) (F : I ⥤ J) : (S.pre F).Map (T.pre F) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

end Sites

open CxSh.Arrow (ofHom)

/-- Coefficients (complexes of abelian sheaves) on a diagram of sites.
Composition is formulated using total arrows so missing definitional
equalities of bases aren't an issue. See also `Coeffs.map`. -/
structure Coeffs (S : Sites.{u} J) where
  obj (i : J) : CxSh.{u,v} (S.obj i)
  move {i j : J} (f : i ⟶ j) : ((S.map f).pullCx (obj j)).Hom (obj i)
  move_id (i : J) : ofHom _ (move (𝟙 i)) = .id _
  move_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) :
    ofHom _ (move (f ≫ g)) = (ofHom _ (move f)).comp (ofHom _ (move g))

namespace Coeffs

variable {S : Sites J} {T : Sites J} {R : Sites J} {Q : Sites J}

@[implicit_reducible]
def atPt (A : Coeffs S) {i j} (f : i ⟶ j) (p) :
    (A.obj j).stalk (S.map f p) ⟶ₖ (A.obj i).stalk p :=
  (A.move f).app p

@[implicit_reducible]
def map (A : Coeffs S) {i j} (f : i ⟶ j) : (A.obj j).Arrow (A.obj i) where
  base := S.map f
  app := A.atPt f
  map := (A.move f).map

@[simp] lemma map_id (A : Coeffs S) (i) : A.map (𝟙 i) = .id _ := A.move_id i

@[ext]
structure Arrow (A : Coeffs S) (B : Coeffs T) where
  app (i : J) : (A.obj i).Arrow (B.obj i)
  naturality {i j : J} (f : i ⟶ j) :
    (B.map f).comp (app j) = (app i).comp (A.map f)

namespace Arrow

variable {A : Coeffs S} {B : Coeffs T} {C : Coeffs R} {D : Coeffs Q}

def base (α : A.Arrow B) : T.Map S where
  app i := (α.app i).base
  naturality f := congrArg CxSh.Arrow.base (α.naturality f).symm

def id (A : Coeffs S) : A.Arrow A where
  app i := .id _
  naturality _ := by simp

def comp (β : B.Arrow C) (α : A.Arrow B) : A.Arrow C where
  app i := (β.app i).comp (α.app i)
  naturality f := by
    rw [← CxSh.Arrow.comp_assoc, β.naturality, CxSh.Arrow.comp_assoc, α.naturality,
      ← CxSh.Arrow.comp_assoc]

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (β : B.Arrow C) (α : A.Arrow B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_base : (id A).base = .id _ := rfl

@[simp] lemma comp_base (β : B.Arrow C) (α : A.Arrow B) :
    (β.comp α).base = α.base.comp β.base := rfl

@[simp] lemma id_comp (α : A.Arrow B) : (id B).comp α = α := by ext i; simp

@[simp] lemma comp_id (α : A.Arrow B) : α.comp (id A) = α := by ext i; simp

end Arrow

/-- A morphism over the identity. -/
structure Hom (A : Coeffs S) (B : Coeffs S) where
  app (i : J) : (A.obj i).Hom (B.obj i)
  commute {i j : J} (f : i ⟶ j) (p : (S.obj i).pt) :
    (B.atPt f p).comp ((app j).app (S.map f p)) =
      ((app i).app p).comp (A.atPt f p)

namespace Hom

variable {A : Coeffs S} {B : Coeffs S} {C : Coeffs S} {D : Coeffs S}

lemma naturality (α : A.Hom B) {i j : J} (f : i ⟶ j) :
    (B.map f).comp (α.app j).arrow = (α.app i).arrow.comp (A.map f) :=
  CxSh.Arrow.ext ((Geom.id_comp (S.map f)).trans (Geom.comp_id _).symm) fun p =>
    heq_of_eq (α.commute f p)

def arrow (α : A.Hom B) : A.Arrow B where
  app i := (α.app i).arrow
  naturality f := α.naturality f

@[simp] lemma arrow_app (α : A.Hom B) (i) : α.arrow.app i = (α.app i).arrow := rfl

@[simp] lemma arrow_base (α : A.Hom B) : α.arrow.base = .id _ := rfl

def id (A : Coeffs S) : A.Hom A where
  app _ := .id _
  commute _ _ := rfl

def comp (β : B.Hom C) (α : A.Hom B) : A.Hom C where
  app i := (β.app i).comp (α.app i)
  commute f p := by
    rw [CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, β.commute,
      Cx.Hom.comp_assoc, α.commute]
    rfl

@[simp] lemma id_app (i) : (id A).app i = .id _ := rfl

@[simp] lemma comp_app (β : B.Hom C) (α : A.Hom B) (i) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl

@[simp] lemma id_arrow : (id A).arrow = .id _ := rfl

@[simp] lemma id_comp (α : A.Hom B) : (id B).comp α = α := rfl
@[simp] lemma comp_id (α : A.Hom B) : α.comp (id A) = α := rfl

lemma commute_apply (α : A.Hom B) {i j : J} (f : i ⟶ j) (p) (k : ℤ) (x) :
    (B.atPt f p).f k (((α.app j).app (S.map f p)).f k x) =
      ((α.app i).app p).f k ((A.atPt f p).f k x) :=
  congrArg (fun g => g.f k x) (α.commute f p)

instance instZero : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ => by simp⟩⟩

instance instAdd : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance instNeg : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance instSub : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance instSMulNat : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

instance instSMulInt : SMul ℤ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ => by ext; simp [commute_apply]⟩⟩

@[simp] lemma zero_app (i) : (0 : A.Hom B).app i = 0 := rfl
@[simp] lemma add_app (α β : A.Hom B) (i) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : A.Hom B) (i) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : A.Hom B) (i) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : A.Hom B) (i) : (n • α).app i = n • α.app i := rfl

end Hom

end Coeffs
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Topos_PushCx
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Cx.fiber.instScalar _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.map_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.H_reindexH _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_add _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.shift_zero _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_shift _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.ofEq_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.post_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.pre_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.s_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.symm_s _root_.OAI.NumberTheory.Transcendence.Cx.Homotopy.trans_s _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.post_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.pre_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.δLinear_apply _root_.OAI.NumberTheory.Transcendence.Cx.ShortExact.π_toFiber _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.add_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comm_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.id_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_d_f _root_.OAI.NumberTheory.Transcendence.Cx.Tower.d_f_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.cycle_fst _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_id _root_.OAI.NumberTheory.Transcendence.Cx.fiber.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.fiber.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_pairingLeft _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.fiber.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.fiber.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_f _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_map _root_.OAI.NumberTheory.Transcendence.Cx.fiber.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_apply _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.eval_map _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_f _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_lift_H _root_.OAI.NumberTheory.Transcendence.Cx.pi.π_map_H _root_.OAI.NumberTheory.Transcendence.Cx.prod.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.inl_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.inr_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.lift_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.prod.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₁_lift _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_f _root_.OAI.NumberTheory.Transcendence.Cx.prod.π₂_lift _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftAdd_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.shiftZero_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.single.map_comp _root_.OAI.NumberTheory.Transcendence.Cx.single.map_id _root_.OAI.NumberTheory.Transcendence.Cx.single.map_mk _root_.OAI.NumberTheory.Transcendence.Cx.single.val_map _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct image of complexes

`f.pushCx`: Termwise direct image.
`f.counitCx A`: the arrow from that to A over f.
`f.pushSection A U`: identifies sections of push with sections of A.
The counit is universal, also in the fibered sense
(`f.intoPush`, `f.intoPush_ext`).
This gives the strictly functorial `Arrow.push` over a commuting square.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh.Arrow

variable {A : CxSh T} {B : CxSh S}

/-- Map on global sections. -/
def global (u : A.Arrow B) : A.globalCx ⟶ₖ B.globalCx :=
  u.onSection (.unit _ _)

@[simp] lemma global_id : (id A).global = .id _ := rfl

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ToposInterop_Sheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Equivalence with Mathlib site sheaves

* `Site.topology`, `mem_topology_iff`: jointly surjective on our chosen points.
* `Sh.presheaf`: chart sections with their restriction maps. Always a sheaf.
* `Sh.toSheaf h` also allows giving any topology equal to the above.
* `Site.shFunctor`: fully faithful, equivalence when stalk universe ≥ site.
* `Site.unitAssocSh`: natural transformation to germ chart sections, locally
  bijective; this exhibits our concrete associated sheaf as sheafification.

Category typeclass instances under scope `OAI.NumberTheory.Transcendence.ToposInterop`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v

namespace Site

variable (S : Site)

def topology : GrothendieckTopology S.Obj where
  sieves U := {R | ∀ p (x : S.ptOver U p),
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i}
  top_mem' U _ x := ⟨U,x,𝟙 U,S.map_id ..,trivial⟩
  pullback_stable' {_ _ R} f h p x := by
    obtain ⟨V,y,g,e,hg⟩ := h p (S.map f p x)
    obtain ⟨W,z,i,j,ei,_,sq⟩ := S.refine_square f g x y e.symm
    refine ⟨W,z,i,ei,show R.arrows (i ≫ f) from ?_⟩
    rw [sq]
    exact R.downward_closed hg j
  transitive' _ _ h _ k p x := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    obtain ⟨W,z,g,rfl,hg⟩ := k hf p y
    exact ⟨W,z,g ≫ f,S.map_comp ..,hg⟩

lemma mem_topology_iff {U : S.Obj} (R : Sieve U) :
    R ∈ S.topology U ↔ ∀ p (x : S.ptOver U p),
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ R.arrows i :=
  Iff.rfl

end Site

variable {S : Site.{u}}

namespace Sh

@[implicit_reducible]
def presheaf (A : Sh.{u,v} S) : S.Objᵒᵖ ⥤ Type (max u v) where
  obj U := A.sheets.Sec U.unop
  map f := ↾(fun s => s.res f.unop)
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

theorem isSheaf (A : Sh S) : Presheaf.IsSheaf S.topology A.presheaf := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R h s hs
  rw [S.mem_topology_iff] at h
  have step (p : S.pt) (x : S.ptOver U p) :
      ∃ a : A p, ∀ (V : S.Obj) (y : S.ptOver V p) (f : V ⟶ U) hf,
        S.map f p y = x → a = (s f hf : A.sheets.Sec V).app p y := by
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    refine ⟨(s f hf : A.sheets.Sec V).app p y, fun W z g hg e => ?_⟩
    obtain ⟨Z,w,i,j,rfl,rfl,sq⟩ := S.refine_square f g y z e.symm
    exact congrArg (fun t : A.sheets.Sec Z => t p w) (hs i j hf hg sq)
  choose a ha using step
  have good : A.sheets.Good a := by
    apply A.sheets.locality
    intro p x
    obtain ⟨V,y,f,e,hf⟩ := h p x
    refine ⟨V,y,f,e,(s f hf : A.sheets.Sec V).good.congr fun q z => ?_⟩
    exact (ha _ _ _ z f hf rfl).symm
  refine ⟨A.sheets.mkSec a good, ?_, fun t ht => ?_⟩
  · intro V f hf
    exact Sheets.Hom.ext (funext fun p => funext fun y => ha p _ _ y f hf rfl)
  · refine Sheets.Hom.ext (funext fun p => funext fun x => ?_)
    obtain ⟨V,y,f,rfl,hf⟩ := h p x
    exact (congrArg (fun z : A.sheets.Sec V => z p y) (ht f hf)).trans
      (ha p _ _ y f hf rfl).symm

@[implicit_reducible]
def toSheaf (A : Sh.{u,v} S) {J : GrothendieckTopology S.Obj}
    (h : S.topology = J) : Sheaf J (Type (max u v)) :=
  ⟨A.presheaf, h ▸ A.isSheaf⟩

variable {A B : Sh.{u,v} S}

def onPresheaf (f : A.Hom B) : A.presheaf ⟶ B.presheaf where
  app _ := ↾(fun s => f.comp s)
  naturality _ _ _ := rfl

theorem bijective_onPresheaf : Function.Bijective (onPresheaf : A.Hom B → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U,y,s,rfl⟩ := A.sheets.exists_sec x
    exact congrArg (fun k : A.presheaf ⟶ B.presheaf =>
      (k.app (op U) s).app p y) h
  · intro k
    refine ⟨Sheets.ofCharts (fun U => k.app (op U))
      (fun _ _ i s => k.naturality_apply i.op s), ?_⟩
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ ?_)
    intro s
    exact Sheets.ofCharts_comp ..

end Sh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

/-- Constants in the stalk; defeq `spStalk` in Transcendence.Geo.QC.Scalar. -/
def Hom.spOs (π : X ⟶ Sp A) (x : X) : A →+* X.Os x :=
  (Pi.evalRingHom X.Os x).comp π.spCoord

lemma Hom.spOs_apply (π : X ⟶ Sp A) (x : X) (a : A) : π.spOs x a = π.spCoord a x := rfl

lemma Hom.pt_ptOs_sp (π : X ⟶ Sp A) (x : X) : π.pt (X.ptOs x) = Sp.pt (π.spOs x) := by
  rw [show π.spOs x = (π.pt (X.ptOs x)).toRingHom by
    ext; exact π.spCoord_apply .., Sp.pt_toRingHom]

end AlgebraicGeometry.Scheme
end
end
end


