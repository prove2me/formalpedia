-- Prove2me | Definitions.hex_1c.hex_18.Def_OAIQ847CP058
-- name    : OAIQ847CP058
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T22:13:46.416006+00:00
-- url     : https://prove2.me/theorems/1c185325-7c1d-5b86-a4f5-d1f622e17a49
-- title:
--   Definitions bundle OAIQ847CP058 of the split of OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 784 declarations of OpenAI's Lean: 142 definitions, 36 inductive types or structures, 48 instances, 551 theorems and 7 other declarations. The definitions and types are `AlgebraicGeometry.IsSFT`, `AlgebraicGeometry.PSpace`, `AlgebraicGeometry.SFT`, `AlgebraicGeometry.SFT.Cart`, `AlgebraicGeometry.SFT.Hom`, `AlgebraicGeometry.Scheme.EtChart`, `AlgebraicGeometry.Scheme.EtChart.of`, `AlgebraicGeometry.Scheme.GeomPt`, `AlgebraicGeometry.Scheme.GeomPt.of`, `AlgebraicGeometry.Scheme.Hom.An`, `AlgebraicGeometry.Scheme.Hom.Chart`, `AlgebraicGeometry.Scheme.Hom.Coord`, `AlgebraicGeometry.Scheme.Hom.EtaleAt`, `AlgebraicGeometry.Scheme.Hom.FPAt`, `AlgebraicGeometry.Scheme.Hom.SmoothAt`, `AlgebraicGeometry.Scheme.Hom.an`, `AlgebraicGeometry.Scheme.Hom.anOf`, `AlgebraicGeometry.Scheme.Hom.anOpenChart`, `AlgebraicGeometry.Scheme.Hom.anSq`, `AlgebraicGeometry.Scheme.Hom.anSupport`, `AlgebraicGeometry.Scheme.Hom.chartOpenAux`, `AlgebraicGeometry.Scheme.Hom.mapOs`, `AlgebraicGeometry.Scheme.Hom.mapOs'`, `AlgebraicGeometry.Scheme.Hom.pt`, `AlgebraicGeometry.Scheme.Hom.ptOpenChart`, `AlgebraicGeometry.Scheme.Hom.rawMap`, `AlgebraicGeometry.Scheme.Hom.spCoord`, `AlgebraicGeometry.Scheme.Hom.unitMap`, `AlgebraicGeometry.Scheme.Os`, `AlgebraicGeometry.Scheme.Raw`, `AlgebraicGeometry.Scheme.RegAt`, `AlgebraicGeometry.Scheme.RegOn`, `AlgebraicGeometry.Scheme.RegOn.sectionOf`, `AlgebraicGeometry.Scheme.germOs`, `AlgebraicGeometry.Scheme.pt`, `AlgebraicGeometry.Scheme.pt.EvalLimit`, `AlgebraicGeometry.Scheme.pt.EvalReg`, `AlgebraicGeometry.Scheme.pt.affineComplexTopology`, `AlgebraicGeometry.Scheme.pt.eval`, `AlgebraicGeometry.Scheme.pt.evalOs` and 138 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_AffineSol`, `Transcendence_Curves_Cover_BaseChange`, `Transcendence_Curves_Cover_Defs`, `Transcendence_Curves_Cover_IsChange`, `Transcendence_Deep_Et_Hensel`, `Transcendence_Deep_Et_Site`, `Transcendence_Deep_ProjectiveLine_Global`, `Transcendence_Fields_Core`, `Transcendence_Geo_An_Basic`, `Transcendence_Geo_An_Etale`, `Transcendence_Geo_An_Eval`, `Transcendence_Geo_An_Henselian`, `Transcendence_Geo_An_HolFamily`, `Transcendence_Geo_An_HolOs`, `Transcendence_Geo_An_HolRing`, `Transcendence_Geo_An_Immersion`, `Transcendence_Geo_An_Plots`, `Transcendence_Geo_An_Polynomial`, `Transcendence_Geo_An_Separated`, `Transcendence_Geo_An_SmoothLift`, `Transcendence_Geo_Analytic_Chart`, `Transcendence_Geo_Analytic_Models`, `Transcendence_Geo_Analytic_Plots`, `Transcendence_Geo_Point_Basic`, `Transcendence_Geo_Point_Cart`, `Transcendence_Geo_Point_Local`, `Transcendence_Geo_Point_SFT`, `Transcendence_Geo_Proj_Defs`, `Transcendence_Geo_QC_BaseChange`, `Transcendence_Geo_Scheme_Stalk`, `Transcendence_Geo_Smooth_Basic`, `Transcendence_Geo_Smooth_Defs`, `Transcendence_Geo_Smooth_Dimension`, `Transcendence_Geo_Smooth_RingBasic`, `Transcendence_Geo_Smooth_RingDefs`, `Transcendence_Geo_Topos_OverPoint`, `Transcendence_Geo_Topos_OverSite`, `Transcendence_Shared_MatOp`, `Transcendence_Shared_MvPolynomial_Hasse`, `Transcendence_Shared_MvPolynomial_Sum`, `Transcendence_Shared_MvPolynomial_Support`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ847CP000`.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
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
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.UniformSpace.Matrix

section
-- module Solutions.OAIQ847CP.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ847CP.Transcendence_AffineSol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine points for varying embeddings

A point of Spec(A) in L above a fixed base map ι:R → L. It is helpful to
keep ι separate instead of making L an R-algebra when multiple embeddings
are in play. The topology, whenever L has one, is pointwise convergence.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {R S L M : Type*}
variable [CommRing R] [CommRing S] [CommRing L] [CommRing M]

structure Sol (ι : R →+* L) (A : Type*) [CommRing A] [Algebra R A] extends A →+* L where
  commutes' (r : R) : toRingHom (algebraMap R A r) = ι r

namespace Sol

variable {ι : R →+* L} {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

instance instFunLike : FunLike (Sol ι A) A L where
  coe x := x.toRingHom
  coe_injective := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have : x = y := DFunLike.coe_injective h
    cases this
    rfl

instance instRingHomClass : RingHomClass (Sol ι A) A L where
  map_zero x := map_zero x.toRingHom
  map_one x := map_one x.toRingHom
  map_add x := map_add x.toRingHom
  map_mul x := map_mul x.toRingHom

@[simp] theorem commutes (x : Sol ι A) (r : R) : x (algebraMap R A r) = ι r := x.commutes' r

theorem map_smul (x : Sol ι A) (r : R) (a : A) : x (r • a) = ι r * x a := by
  rw [Algebra.smul_def, map_mul, commutes]

@[ext] theorem ext {x y : Sol ι A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h

@[simp] theorem coe_toRingHom (x : Sol ι A) : ⇑x.toRingHom = x := rfl

@[simp] theorem coe_mk (x : A →+* L) (hx) : ⇑(mk (ι := ι) x hx) = x := rfl

/-- Transport along a change of base map; keeps underlying function. -/
def ofEq (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') : Sol ι' A :=
  ⟨x.toRingHom, e ▸ x.commutes⟩

@[simp] theorem ofEq_apply (x : Sol ι A) {ι' : R →+* L} (e : ι = ι') (a : A) :
    x.ofEq e a = x a := rfl

def equivAlgHom [Algebra R L] :
    Sol (algebraMap R L) A ≃ (A →ₐ[R] L) where
  toFun x := { x.toRingHom with commutes' := x.commutes }
  invFun f := ⟨f.toRingHom, f.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equivAlgHom_apply [Algebra R L] (x : Sol (algebraMap R L) A) (a : A) :
    equivAlgHom x a = x a := rfl

@[simp] theorem equivAlgHom_symm_apply [Algebra R L] (x : A →ₐ[R] L) (a : A) :
    equivAlgHom.symm x a = x a := rfl

def map (x : Sol ι A) (σ : L →+* M) : Sol (σ.comp ι) A :=
  ⟨σ.comp x.toRingHom, fun r => congrArg σ (x.commutes r)⟩

@[simp] theorem map_apply (x : Sol ι A) (σ : L →+* M) (a : A) :
    x.map σ a = σ (x a) := rfl

def comp (x : Sol ι B) (f : A →ₐ[R] B) : Sol ι A :=
  ⟨x.toRingHom.comp f.toRingHom, fun r => by simp⟩

@[simp] theorem comp_apply (x : Sol ι B) (f : A →ₐ[R] B) (a : A) :
    x.comp f a = x (f a) := rfl

def restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) : Sol (ι.comp (algebraMap S R)) A :=
  ⟨x.toRingHom, fun s => by rw [IsScalarTower.algebraMap_apply S R A, x.commutes']; rfl⟩

@[simp] theorem restrictScalars_apply (S : Type*) [CommRing S] [Algebra S R] [Algebra S A]
    [IsScalarTower S R A] (x : Sol ι A) (a : A) :
    x.restrictScalars S a = x a := rfl

section Topology
open Topology
variable [TopologicalSpace L]

instance instTopologicalSpace : TopologicalSpace (Sol ι A) := .induced (fun x => (x : A → L)) inferInstance

theorem isEmbedding : IsEmbedding fun x : Sol ι A => (x : A → L) :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

@[fun_prop] theorem continuous_apply (a : A) : Continuous fun x : Sol ι A => x a :=
  (_root_.continuous_apply _).comp isEmbedding.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : X → Sol ι A) :
    Continuous f ↔ ∀ a, Continuous fun x => f x a :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

@[fun_prop] theorem continuous_comp (f : A →ₐ[R] B) :
    Continuous fun x : Sol ι B => x.comp f :=
  (continuous_iff _).mpr fun _ => continuous_apply _

end Topology

open TensorProduct

section Tensor

variable [Algebra R S] {σ : S →+* L}

def restrictTensor (x : Sol σ (S ⊗[R] A)) : Sol (σ.comp (algebraMap R S)) A :=
  (x.restrictScalars R).comp Algebra.TensorProduct.includeRight

@[simp] theorem restrictTensor_apply (x : Sol σ (S ⊗[R] A)) (a : A) :
    x.restrictTensor a = x (1 ⊗ₜ[R] a) := rfl

noncomputable def extendTensor (x : Sol (σ.comp (algebraMap R S)) A) : Sol σ (S ⊗[R] A) := by
  letI := σ.toAlgebra
  letI := (σ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact equivAlgHom.symm <|
    Algebra.TensorProduct.lift (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..)

@[simp] theorem extendTensor_tmul (x : Sol (σ.comp (algebraMap R S)) A) (s : S) (a : A) :
    x.extendTensor (s ⊗ₜ[R] a) = σ s * x a := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId S L) (equivAlgHom x) (fun _ _ => Commute.all ..) s a

noncomputable def tensorEquiv : Sol σ (S ⊗[R] A) ≃ Sol (σ.comp (algebraMap R S)) A where
  toFun := restrictTensor
  invFun := extendTensor
  left_inv x := by
    ext v
    induction v with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul s a =>
      rw [extendTensor_tmul, restrictTensor_apply, ← Sol.map_smul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  right_inv x := by ext; simp

end Tensor

end Sol
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Punctured lines and finite covers

We routinely work with restriction and base change; to avoid confusion between
maps on rings and points we use lowercase `a` etc. for ring elements, `p` for points.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial

structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0

variable {k : Type} [Field k]

namespace Line

variable (L : Line k)

/-- Coordinate ring (`Localization.Away`, with a short type name and instances). -/
def R : Type := Localization.Away L.d

instance instCommRingR : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
instance instAlgebraR : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
instance instAlgebraPolynomialR : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
instance instIsScalarTowerPolynomialR : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
instance instAwayPolynomialDR : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))

theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d

def t : L.R := algebraMap k[X] L.R X

variable {M : Type*} [CommRing M] (ι : k →+* M)

/-- Evaluation at a point where the denominator doesn't vanish. -/
def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩

@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp

variable {ι}

theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f

theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this

theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p

end Line

/-- Finite étale cover (given by its affine coordinate ring) of a punctured line.
We keep the k[X]- and k-actions explicit, for convenience when restricting scalars. -/
structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]

namespace Cover
variable {L : Line k}

attribute [instance] ring alg poly base towerPoly tower finite etale
instance instCoeSortType : CoeSort (Cover L) Type := ⟨carrier⟩

variable (A : Cover L)

def t : A := algebraMap L.R A L.t

variable {M : Type*} [CommRing M]

abbrev Pt (ι : k →+* M) := Sol ι A

def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t

abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}

@[fun_prop] theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _

variable {A} {B : Cover L}

/-- Map on points induced by an algebra hom. -/
def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)

@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl

@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]

@[fun_prop] theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _

end Cover

end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_IsChange
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar extension along an explicit ring hom

We give a convenient version of the universal property, as bijectivity
on solutions, with the base map as explicit data instead of an instance.
This makes composing, working with several maps at once (e.g. several
embeddings of number fields), and applying this universal property
particularly easy. We relate to the usual tensor product.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct Module

variable {R S T K A B C : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K]
  [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra S B] [Algebra T C]

def Sol.pre (σ : R →+* S) (f : A →+* B)
    (hf : ∀ r, f (algebraMap R A r) = algebraMap S B (σ r))
    {g : S →+* K} (x : Sol g B) : Sol (g.comp σ) A :=
  ⟨x.toRingHom.comp f, fun r => by simp [hf]⟩

structure IsChange (σ : R →+* S) (f : A →+* B) : Prop where
  commutes (r : R) : f (algebraMap R A r) = algebraMap S B (σ r)
  bijective {K : Type} [CommRing K] (g : S →+* K) :
    Function.Bijective (Sol.pre σ f commutes (g := g))

namespace IsChange

variable {σ : R →+* S} {f : A →+* B} (h : IsChange σ f)

def sol (g : S →+* K) : Sol g B ≃ Sol (g.comp σ) A :=
  Equiv.ofBijective _ (h.bijective g)

@[simp] theorem sol_apply (g : S →+* K) (x : Sol g B) (a : A) :
    h.sol g x a = x (f a) := rfl

@[simp] theorem sol_symm_apply (g : S →+* K) (x : Sol (g.comp σ) A) (a : A) :
    (h.sol g).symm x (f a) = x a :=
  DFunLike.congr_fun ((h.sol g).apply_symm_apply x) a

def lift (g : S →+* K) (p : A →+* K) (hp : ∀ r, p (algebraMap R A r) = g (σ r)) : B →+* K :=
  ((h.sol g).symm ⟨p,hp⟩).toRingHom

@[simp] theorem lift_algebraMap (g : S →+* K) (p : A →+* K) (hp) (s : S) :
    h.lift g p hp (algebraMap S B s) = g s := Sol.commutes' _ _

@[simp] theorem lift_apply (g : S →+* K) (p : A →+* K) (hp) (a : A) :
    h.lift g p hp (f a) = p a := h.sol_symm_apply g ⟨p,hp⟩ _

section
include h

theorem sol_ext {g : S →+* K} {x y : Sol g B} (e : ∀ a, x (f a) = y (f a)) : x = y :=
  (h.sol g).injective <| Sol.ext e

theorem hom_ext {x y : B →+* K}
    (e₁ : ∀ s, x (algebraMap S B s) = y (algebraMap S B s))
    (e₂ : ∀ a, x (f a) = y (f a)) : x = y := by
  let g := y.comp (algebraMap S B)
  have : (⟨x,e₁⟩ : Sol g B) = ⟨y, fun _ => rfl⟩ := h.sol_ext e₂
  exact congrArg Sol.toRingHom this

theorem smul (r : R) (a : A) : f (r • a) = σ r • f a := by
  simp [Algebra.smul_def, h.commutes]

end

theorem comp {τ : S →+* T} {f' : B →+* C} (h' : IsChange τ f') (h : IsChange σ f) :
    IsChange (τ.comp σ) (f'.comp f) :=
  ⟨by simp [h.commutes, h'.commutes], fun g =>
    (h.bijective (g.comp τ)).comp (h'.bijective g)⟩

theorem ofEquiv {B' : Type} [CommRing B'] [Algebra R B'] (e : A ≃ₐ[R] B') :
    IsChange (RingHom.id R) e.toAlgHom.toRingHom := by
  refine ⟨e.commutes, fun g => ?_⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(fun x => x.comp e.symm.toAlgHom), ?_, ?_⟩ <;>
    intro x <;> ext a <;> simp [Sol.pre]

section Vertical

variable {D E : Type} [CommRing D] [CommRing E]
  [Algebra A D] [Algebra R D] [Algebra B E] [Algebra S E]
  [IsScalarTower R A D] [IsScalarTower S B E]
  {p : D →+* E}

include h

theorem vertical (hp : IsChange f p) : IsChange σ p := by
  refine ⟨fun r => ?_, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply R A D, hp.commutes, h.commutes,
      IsScalarTower.algebraMap_apply S B E]
  · have e₁ : ∀ a, x (p a) = y (p a) := DFunLike.congr_fun e
    apply Sol.ext
    change ∀ a, x.toRingHom a = y.toRingHom a
    refine DFunLike.congr_fun (hp.hom_ext (x := x.toRingHom) (y := y.toRingHom) ?_ e₁)
    change ∀ b, (x.toRingHom.comp (algebraMap B E)) b = (y.toRingHom.comp (algebraMap B E)) b
    refine DFunLike.congr_fun
      (h.hom_ext (x := x.toRingHom.comp (algebraMap B E)) (y := y.toRingHom.comp (algebraMap B E)) ?_ ?_)
    · intro s
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, Sol.coe_toRingHom, Sol.commutes]
    · intro a
      simp only [RingHom.comp_apply, ← hp.commutes, Sol.coe_toRingHom, e₁]
  · let y := (h.sol g).symm (x.comp (IsScalarTower.toAlgHom R A D))
    have u (a : A) : x.toRingHom (algebraMap A D a) = y.toRingHom (f a) := by simp [y]
    refine ⟨⟨hp.lift y.toRingHom x.toRingHom u, fun s => ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    rw [IsScalarTower.algebraMap_apply S B E, hp.lift_algebraMap, y.commutes']

theorem of_vertical (hp : IsChange σ p)
    (hp' : ∀ a, p (algebraMap A D a) = algebraMap B E (f a)) : IsChange f p := by
  refine ⟨hp', fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · have u := hp.sol_ext (x := x.restrictScalars S) (y := y.restrictScalars S) (DFunLike.congr_fun e)
    exact Sol.ext fun a => by exact DFunLike.congr_fun u a
  · let t := g.comp (algebraMap S B)
    have ec (r : R) : x.toRingHom (algebraMap R D r) = t (σ r) := by
      rw [IsScalarTower.algebraMap_apply R A D, x.commutes', RingHom.comp_apply, h.commutes]; rfl
    let y := hp.lift t x.toRingHom ec
    refine ⟨⟨y, ?_⟩, Sol.ext fun a => hp.lift_apply ..⟩
    change ∀ b, (y.comp (algebraMap B E)) b = g b
    refine DFunLike.congr_fun (h.hom_ext ?_ ?_)
    · intro s
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hp.lift_algebraMap]
      rfl
    · intro a
      rw [RingHom.comp_apply, ← hp', hp.lift_apply, x.commutes']
      rfl

end Vertical

section Unique

variable {B' : Type} [CommRing B'] [Algebra S B'] {f' : A →+* B'} (h' : IsChange σ f')

def compareHom : B →ₐ[S] B' where
  __ := h.lift (algebraMap S B') f' h'.commutes
  commutes' _ := h.lift_algebraMap ..

@[simp] theorem compareHom_apply (a : A) : h.compareHom h' (f a) = f' a := h.lift_apply ..

theorem compareHom_inv :
    (h'.compareHom h).comp (h.compareHom h') = AlgHom.id S B := by
  suffices ((h'.compareHom h).comp (h.compareHom h')).toRingHom = RingHom.id B from
    DFunLike.ext _ _ fun b => by exact DFunLike.congr_fun this b
  apply h.hom_ext <;> simp

def compare : B ≃ₐ[S] B' :=
  AlgEquiv.ofAlgHom (h.compareHom h') (h'.compareHom h)
    (h'.compareHom_inv h) (h.compareHom_inv h')

@[simp] theorem compare_apply (a : A) : h.compare h' (f a) = f' a := h.compareHom_apply ..

@[simp] theorem compare_symm : (h.compare h').symm = h'.compare h := rfl

end Unique

section Tensor
variable [Algebra R S]

theorem tensor (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] :
    IsChange (algebraMap R S) (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom :=
  ⟨by intro; simp [← IsScalarTower.algebraMap_apply],
    fun _ => Sol.tensorEquiv.bijective⟩

variable (h : IsChange (algebraMap R S) f)

def tensorEquiv : S ⊗[R] A ≃ₐ[S] B :=
  (tensor R S A).compare h

@[simp] theorem tensorEquiv_tmul (s : S) (a : A) :
    h.tensorEquiv (s ⊗ₜ[R] a) = s • f a := by
  have : h.tensorEquiv (1 ⊗ₜ[R] a) = f a := (tensor R S A).compare_apply h a
  rw [← this, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Tensor

include h in
@[elab_as_elim] theorem induction {motive : B → Prop}
    (smul : ∀ s : S, ∀ a : A, motive (s • f a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b := by
  let := σ.toAlgebra
  change IsChange (algebraMap R S) f at h
  obtain ⟨b,rfl⟩ := h.tensorEquiv.surjective b
  induction b with
  | zero => rw [map_zero]; simpa using smul 0 0
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul => rw [h.tensorEquiv_tmul]; apply smul

section Basis
variable {ι : Type*}

def basis (b : Basis ι R A) : Basis ι S B := by
  letI := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  exact (b.baseChange S).map h'.tensorEquiv.toLinearEquiv

@[simp] theorem basis_apply (b : Basis ι R A) (i : ι) :
    h.basis b i = f (b i) := by
  let := σ.toAlgebra
  have h' : IsChange (algebraMap R S) f := h
  rw [basis, Basis.map_apply, Basis.baseChange_apply]
  exact (tensor R S A).compare_apply h' _

end Basis

def solHomeomorph [TopologicalSpace K] [IsTopologicalRing K] (g : S →+* K) :
    Sol g B ≃ₜ Sol (g.comp σ) A where
  toEquiv := h.sol g
  continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
  continuous_invFun := by
    change Continuous (h.sol g).symm
    refine (Sol.continuous_iff _).mpr fun b => ?_
    induction b using h.induction with
    | smul =>
      simp only [Sol.map_smul, sol_symm_apply]
      exact continuous_const.mul (Sol.continuous_apply _)
    | add _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy

end IsChange

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Curves_Cover_BaseChange
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Base change on covers

`A.map σ` is an explicit change of base. `Cover.Change σ A B` allows more
flexibility: specify a cartesian square between any covers of lines related
by the given homomorphism of ground fields. This keeps maps and compositions
available without having to transport along equalities of lines.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Polynomial Module TensorProduct

variable {k K E : Type} [Field k] [Field K] [Field E]
  {S : Type} [CommRing S]

namespace Line

@[ext] theorem ext {L M : Line k} (h : L.d = M.d) : L = M := by
  cases L; cases M; cases h; rfl

structure Change (σ : k →+* K) (L : Line k) (M : Line K) : Prop where
  d : M.d = L.d.map σ

variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}

namespace Change

theorem id (L : Line k) : Change (RingHom.id k) L L := ⟨by simp⟩

theorem comp (h' : Change τ M N) (h : Change σ L M) : Change (τ.comp σ) L N :=
  ⟨by rw [h'.d, h.d, Polynomial.map_map]⟩

variable (h : Change σ L M)
include h

theorem eval₂_d (g : K →+* S) (z : S) : M.d.eval₂ g z = L.d.eval₂ (g.comp σ) z := by
  rw [h.d, eval₂_map]

def sol : Sol ((algebraMap K M.R).comp σ) L.R :=
  L.eval _ M.t (by
    rw [← h.eval₂_d]
    exact M.eval_isUnit ⟨RingHom.id _, fun _ => rfl⟩)

def hom : L.R →+* M.R := h.sol.toRingHom

@[simp] theorem hom_t : h.hom L.t = M.t := L.eval_t ..

@[simp] theorem hom_base (a : k) : h.hom (algebraMap k L.R a) = algebraMap K M.R (σ a) :=
  h.sol.commutes _

@[simp] theorem hom_poly (p : k[X]) :
    h.hom (algebraMap k[X] L.R p) = algebraMap K[X] M.R (p.map σ) := by
  let y : Sol (algebraMap K M.R) M.R := ⟨RingHom.id _, fun _ => rfl⟩
  change h.sol _ = y (algebraMap K[X] M.R (p.map σ))
  rw [L.sol_poly, M.sol_poly, eval₂_map, show h.sol L.t = M.t from h.hom_t]
  rfl

theorem isChange : IsChange σ h.hom := by
  refine ⟨h.hom_base, fun g => ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · apply M.sol_ext
    rw [← h.hom_t]
    exact DFunLike.congr_fun e L.t
  · refine ⟨M.eval g (x L.t) (by rw [h.eval₂_d]; exact L.eval_isUnit x), L.sol_ext ?_⟩
    simp [Sol.pre]

end Change

theorem hom_ext (L : Line k) {f g : L.R →+* S}
    (hb : ∀ r, f (algebraMap k L.R r) = g (algebraMap k L.R r)) (ht : f L.t = g L.t) :
    f = g := by
  have : (⟨f,hb⟩ : Sol (g.comp (algebraMap k L.R)) L.R) = ⟨g, fun _ => rfl⟩ :=
    L.sol_ext ht
  exact congrArg Sol.toRingHom this

theorem Change.hom_id (L : Line k) : (Change.id L).hom = RingHom.id L.R :=
  L.hom_ext (by simp) (by simp)

end Line

variable {L : Line k} {M : Line K} {N : Line E} {σ : k →+* K} {τ : K →+* E}

namespace Cover

structure Change (σ : k →+* K) (A : Cover L) (B : Cover M) extends A →+* B where
  line : Line.Change σ L M
  isChangeR : IsChange line.hom toRingHom

variable {A : Cover L} {B : Cover M} {C : Cover N}

namespace Change

instance instFunLikeCarrier : FunLike (Change σ A B) A B where
  coe e := e.toRingHom
  coe_injective := by
    rintro ⟨e,_⟩ ⟨f,_⟩ h
    have : e = f := DFunLike.coe_injective h
    cases this; rfl

@[ext] theorem ext {e f : Change σ A B} (h : ∀ a, e a = f a) : e = f :=
  DFunLike.ext _ _ h

variable (e : Change σ A B)

@[simp] theorem coe_toRingHom : ⇑e.toRingHom = e := rfl

theorem isChange : IsChange σ e.toRingHom := e.line.isChange.vertical e.isChangeR

@[simp] theorem map_L (r : L.R) :
    e (algebraMap L.R A r) = algebraMap M.R B (e.line.hom r) :=
  e.isChangeR.commutes r

@[simp] theorem map_t : e A.t = B.t := by simp [t]

@[simp] theorem map_base (r : k) : e (algebraMap k A r) = algebraMap K B (σ r) :=
  e.isChange.commutes r

@[simp] theorem map_poly (p : k[X]) :
    e (algebraMap k[X] A p) = algebraMap K[X] B (p.map σ) := by
  rw [IsScalarTower.algebraMap_apply k[X] L.R A, map_L, e.line.hom_poly,
    ← IsScalarTower.algebraMap_apply]

@[elab_as_elim]
theorem induction {motive : B → Prop}
    (smul : ∀ s : K, ∀ a : A, motive (s • e a))
    (add : ∀ x y, motive x → motive y → motive (x+y)) (b : B) : motive b :=
  e.isChange.induction smul add b

def basis {ι : Type*} (b : Basis ι L.R A) : Basis ι M.R B := e.isChangeR.basis b

@[simp] theorem basis_apply {ι : Type*} (b : Basis ι L.R A) (i : ι) :
    e.basis b i = e (b i) := e.isChangeR.basis_apply b i

def pt (ι : K →+* S) : B.Pt ι ≃ A.Pt (ι.comp σ) := e.isChange.sol ι

@[simp] theorem pt_apply (ι : K →+* S) (p : B.Pt ι) (a : A) : e.pt ι p a = p (e a) := rfl

@[simp] theorem pt_symm_apply (ι : K →+* S) (p : A.Pt (ι.comp σ)) (a : A) :
    (e.pt ι).symm p (e a) = p a :=
  e.isChange.sol_symm_apply ι p a

@[simp] theorem z_pt (ι : K →+* S) (p : B.Pt ι) : A.z (e.pt ι p) = B.z p := by simp [z]

@[simp] theorem z_pt_symm (ι : K →+* S) (p : A.Pt (ι.comp σ)) :
    B.z ((e.pt ι).symm p) = A.z p := by
  rw [← e.z_pt, Equiv.apply_symm_apply]

def fiber (ι : K →+* S) (z : S) : B.Fiber ι z ≃ A.Fiber (ι.comp σ) z :=
  Equiv.subtypeEquiv (e.pt ι) (by simp)

@[simp] theorem fiber_apply (ι : K →+* S) (z : S) (p : B.Fiber ι z) :
    (e.fiber ι z p).val = e.pt ι p.val := rfl

@[simp] theorem fiber_symm_apply (ι : K →+* S) (z : S) (p : A.Fiber (ι.comp σ) z) :
    ((e.fiber ι z).symm p).val = (e.pt ι).symm p.val := rfl

section Homeomorph
variable [TopologicalSpace S] [IsTopologicalRing S] {ι : K →+* S} {ι₀ : k →+* S}

/-- Homeomorphism of points (on the nose also for compatible embeddings that
don't definitionally form a commuting triangle). -/
def homeo (h : ι.comp σ = ι₀) : B.Pt ι ≃ₜ A.Pt ι₀ :=
  (e.isChange.solHomeomorph ι).trans
    { toFun := fun p => p.ofEq h
      invFun := fun p => p.ofEq h.symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _
      continuous_invFun := (Sol.continuous_iff _).mpr fun _ => Sol.continuous_apply _ }

@[simp] theorem homeo_apply (h : ι.comp σ = ι₀) (p : B.Pt ι) (a : A) :
    e.homeo h p a = p (e a) := rfl

@[simp] theorem homeo_symm_apply (h : ι.comp σ = ι₀) (p : A.Pt ι₀) (a : A) :
    (e.homeo h).symm p (e a) = p a :=
  DFunLike.congr_fun ((e.homeo h).apply_symm_apply p) _

@[simp] theorem z_homeo (h : ι.comp σ = ι₀) (p : B.Pt ι) :
    A.z (e.homeo h p) = B.z p := by simp [z]

@[simp] theorem z_homeo_symm (h : ι.comp σ = ι₀) (p : A.Pt ι₀) :
    B.z ((e.homeo h).symm p) = A.z p := by
  rw [← e.z_homeo h, Homeomorph.apply_symm_apply]

@[fun_prop] theorem continuous_pt (ι : K →+* S) : Continuous (e.pt ι) :=
  (e.homeo rfl).continuous

@[fun_prop] theorem continuous_pt_symm (ι : K →+* S) : Continuous (e.pt ι).symm :=
  (e.homeo rfl).symm.continuous

end Homeomorph

def ofIsChange (h : Line.Change σ L M) (f : A →+* B) (hf : IsChange σ f)
    (ht : f A.t = B.t) : Change σ A B where
  toRingHom := f
  line := h
  isChangeR := by
    refine h.isChange.of_vertical hf ?_
    change ∀ r, (f.comp (algebraMap L.R A)) r = ((algebraMap M.R B).comp h.hom) r
    refine DFunLike.congr_fun (L.hom_ext ?_ ?_)
    · intro r
      simp [← IsScalarTower.algebraMap_apply, hf.commutes]
    · simpa [t] using ht

def comp (d : Change τ B C) (e : Change σ A B) : Change (τ.comp σ) A C :=
  ofIsChange (d.line.comp e.line) _ (d.isChange.comp e.isChange) (by simp)

@[simp] theorem comp_apply (d : Change τ B C) (e : Change σ A B) (a : A) :
    d.comp e a = d (e a) := rfl

def ofEquiv {A' : Cover L} (f : A ≃ₐ[L.R] A') : Change (RingHom.id k) A A' where
  toRingHom := f.toAlgHom.toRingHom
  line := Line.Change.id L
  isChangeR := by
    rw [Line.Change.hom_id]
    exact .ofEquiv f

@[simp] theorem ofEquiv_apply {A' : Cover L} (f : A ≃ₐ[L.R] A') (a : A) :
    ofEquiv f a = f a := rfl

def id (A : Cover L) : Change (RingHom.id k) A A := ofEquiv (AlgEquiv.refl)

@[simp] theorem id_apply (a : A) : id A a = a := rfl

def ofEq {σ' : k →+* K} (h : σ = σ') : Change σ' A B where
  toRingHom := e.toRingHom
  line := h ▸ e.line
  isChangeR := by subst σ'; exact e.isChangeR

@[simp] theorem ofEq_apply {σ' : k →+* K} (h : σ = σ') (a : A) :
    e.ofEq h a = e a := rfl

variable {A' : Cover L} {B' : Cover M}

def lift (f : A →+* B')
    (hf : ∀ r, f (algebraMap L.R A r) = algebraMap M.R B' (e.line.hom r)) :
    B →ₐ[M.R] B' where
  __ := e.isChangeR.lift (algebraMap M.R B') f hf
  commutes' := e.isChangeR.lift_algebraMap _ _ _

@[simp] theorem lift_apply (f : A →+* B') (hf) (a : A) :
    e.lift f hf (e a) = f a := e.isChangeR.lift_apply _ f hf a

end Change
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Et_Hensel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting over henselian local rings

We work with Mathlib's `HenselianLocalRing`.
Via local presentations by standard étale algebras, we show smooth algebras
lift residue-field-valued points. In particular multivariate Hensel's lemma
(square system with unit Jacobian).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open IsLocalRing

/-- Strictly henselian local ring. -/
class StrictHenselian (R : Type*) [CommRing R] : Prop extends HenselianLocalRing R where
  sepClosed : IsSepClosed (ResidueField R)

attribute [instance] StrictHenselian.sepClosed

lemma isSepClosed_transfer {K L : Type*} [Field K] [Field L] [IsSepClosed L]
    (e : K ≃+* L) : IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
  obtain ⟨y, rfl⟩ := (show Function.Surjective e.toRingHom from e.surjective) x
  rw [Polynomial.eval₂_at_apply, map_eq_zero] at hx
  exact ⟨y, hx⟩

instance (priority := 100) instStrictHenselianOfIsSepClosed (K : Type*) [Field K] [IsSepClosed K] : StrictHenselian K where
  sepClosed := isSepClosed_transfer
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩).symm

namespace Hensel

open Polynomial

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

section

variable [Algebra A R]

theorem stdEtale_pair_lift (P : StandardEtalePair A)
    (f : P.Ring →ₐ[A] ResidueField R) :
    ∃ g : P.Ring →ₐ[A] R, (IsScalarTower.toAlgHom A R (ResidueField R)).comp g = f := by
  have h := P.hasMap_X.map f
  obtain ⟨a, ha, ha'⟩ := ((HenselianLocalRing.TFAE R).out (1-1) (2-1) rfl rfl).mp (show HenselianLocalRing R from ‹_›)
    (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
    (by rw [aeval_map_algebraMap]; exact h.1)
    (by rw [derivative_map, aeval_map_algebraMap]; exact h.isUnit_derivative_f.ne_zero)
  have ha'' : algebraMap R (ResidueField R) a = f P.X := ha'
  have hmap : P.HasMap a := by
    rw [Polynomial.IsRoot, eval_map_algebraMap] at ha
    refine ⟨ha, IsUnit.of_map (residue R) _ ?_⟩
    rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply, ha'']
    exact h.2
  refine ⟨P.lift a hmap, P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
  exact ha''

theorem stdEtale_lift [Algebra.IsStandardEtale A S]
    (f : S →ₐ[A] ResidueField R) : ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation A S) := inferInstance
  obtain ⟨g, hg⟩ := stdEtale_pair_lift P.P (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, fun s => ?_⟩
  simpa using DFunLike.congr_fun hg (P.equivRing s)

theorem changeBase {B : Type*} [CommRing B] [Algebra A B] [Algebra B S]
    [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
    (f : S →ₐ[A] ResidueField R) (g : B →ₐ[A] R)
    (hw : ∀ b, residue R (g b) = f (algebraMap B S b)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  let := g.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
  let F : S →ₐ[B] ResidueField R :=
    { f with
      commutes' := by
        intro b
        rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
        exact (hw b).symm }
  obtain ⟨g', hg'⟩ := stdEtale_lift F
  exact ⟨g'.restrictScalars A, hg'⟩

theorem mv_surjective {ι : Type*} (f : MvPolynomial ι A →ₐ[A] ResidueField R) :
    ∃ g : MvPolynomial ι A →ₐ[A] R, ∀ p, residue R (g p) = f p := by
  choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
  have h : (IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r) = f := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr i
  exact ⟨MvPolynomial.aeval r, DFunLike.congr_fun h⟩

/-- Smooth algebras lift points valued in the residue field of a henselian local ring. -/
theorem smooth_lift [Algebra.Smooth A S] (f : S →ₐ[A] ResidueField R) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨x, hx, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker f.toRingHom)
  have hx : IsUnit (f x) := isUnit_iff_ne_zero.mpr hx
  let f' : Localization.Away x →ₐ[A] ResidueField R := IsLocalization.Away.liftAlgHom x hx
  obtain ⟨g, hg⟩ := mv_surjective
    (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
  obtain ⟨g', hg'⟩ := changeBase f' g hg
  refine ⟨g'.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg']
  simp [f']

end

end Hensel

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Point_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of a scheme

We use the syntax `X.pt A` for the type of A-valued points of X.
Working with the functor of points lets us do diagram chases with schemes
by elementwise reasoning over variable rings.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {R S A B C : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

/-- Sp is shorthand for Spec of an unbundled commutative ring. -/
abbrev Sp (R : Type u) [CommRing R] : Scheme.{u} := Spec (.of R)

/-- Induced morphism of schemes between spectra of unbundled rings. -/
def Sp.map (f : A →+* B) : Sp B ⟶ Sp A :=
  Spec.map (CommRingCat.ofHom f)

/-- The type of A-valued points of X; wraps a morphism from Spec A. -/
@[ext] structure Scheme.pt (X : Scheme.{u}) (A : Type u) [CommRing A] where
  hom : Sp A ⟶ X

/-- The map on points induced by a morphism of schemes. -/
def Scheme.Hom.pt (f : X ⟶ Y) (x : X.pt A) : Y.pt A :=
  ⟨x.hom ≫ f⟩

/-- Action of ring maps on points of X. -/
def Scheme.pt.map (x : X.pt A) (f : A →+* B) : X.pt B :=
  ⟨Sp.map f ≫ x.hom⟩

namespace Sp

@[simp] theorem map_id : map (RingHom.id A) = 𝟙 (Sp A) :=
  Spec.map_id _

@[reassoc]
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = map g ≫ map f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

/-- Extract the ring homomorphism corresponding to a morphism
between unbundled affine schemes. -/
def pre (f : Sp B ⟶ Sp A) : A →+* B :=
  (Spec.preimage f).hom

@[simp] theorem pre_map (f : A →+* B) : pre (map f) = f :=
  congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom f))

@[simp] theorem map_pre (f : Sp B ⟶ Sp A) : map (pre f) = f :=
  Spec.map_preimage f

end Sp

namespace Scheme.pt

lemma hom_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).hom = x.hom ≫ f := rfl

lemma hom_map (x : X.pt A) (g : A →+* B) :
    (x.map g).hom = Sp.map g ≫ x.hom := rfl

@[simp] lemma pt_id (x : X.pt A) : Scheme.Hom.pt (𝟙 X) x = x := by
  apply Scheme.pt.ext
  rw [hom_pt, Category.comp_id]

@[simp] lemma pt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pt A) :
    (f ≫ g).pt x = g.pt (f.pt x) :=
  Scheme.pt.ext (Category.assoc x.hom f g).symm

@[simp] lemma pt_map (f : X ⟶ Y) (x : X.pt A) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Scheme.pt.ext (Category.assoc _ _ _)

@[simp] lemma map_id (x : X.pt A) : x.map (RingHom.id A) = x := by
  apply Scheme.pt.ext
  rw [hom_map, Sp.map_id, Category.id_comp]

@[simp] lemma map_map (x : X.pt A) (f : A →+* B) (g : B →+* C) :
    (x.map f).map g = x.map (g.comp f) := by
  apply Scheme.pt.ext
  rw [hom_map, hom_map, hom_map, Sp.map_comp, Category.assoc]

end Scheme.pt

def Sp.pt (f : R →+* A) : (Sp R).pt A :=
  ⟨Sp.map f⟩

def Scheme.pt.toRingHom (x : (Sp R).pt A) : R →+* A :=
  Sp.pre x.hom

namespace Sp

lemma hom_pt (f : R →+* A) : (pt f).hom = map f := rfl

@[simp] lemma pt_toRingHom (x : (Sp R).pt A) : pt x.toRingHom = x :=
  Scheme.pt.ext (map_pre _)

@[simp] lemma toRingHom_pt (f : R →+* A) : (pt f).toRingHom = f :=
  pre_map _

@[simp] lemma pt_map (f : R →+* A) (g : A →+* B) :
    (pt f).map g = pt (g.comp f) :=
  Scheme.pt.ext (map_comp g f).symm

@[simp] lemma map_pt (g : R →+* S) (x : (Sp S).pt A) :
    (map g).pt x = pt (x.toRingHom.comp g) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_pt, hom_pt, map_comp]
  unfold Scheme.pt.toRingHom
  rw [map_pre]

@[simp] lemma toRingHom_map (x : (Sp R).pt A) (g : A →+* B) :
    (x.map g).toRingHom = g.comp x.toRingHom := by
  rw [← pt_toRingHom x, pt_map, toRingHom_pt, toRingHom_pt]

def ptEquiv : (Sp R).pt A ≃ (R →+* A) where
  toFun := Scheme.pt.toRingHom
  invFun := pt
  left_inv := pt_toRingHom
  right_inv := toRingHom_pt

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Topos_OverSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The point-tested site of a class of arrows

This is a common infrastructure for the étale site and the valuation-pair
site used in primitive comparison. The input is a category with pullbacks, a
class of arrows and a family of "points" represented by test objects. Each
object then supports a site whose charts are the specified arrows into that
object and whose points are maps from test objects. We describe the site
and the geometric maps induced by morphisms.

This file defines the sites and points. Subsequent files develop their API.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [Category.{0} C]

variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}

/-- A point in `X` sampled by a test object. -/
structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X


/-- Lightweight equivalent of `P.Over ⊤ X`, avoiding semireducible type
equalities. -/
structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom

namespace OverChart

/-- Arrows in `OverChart`. -/
@[ext] structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : left ≫ V.hom = U.hom

instance instCategory : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.left ≫ g.left, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)

@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl

@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left := rfl

@[ext] theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h

attribute [reassoc (attr := simp)] Hom.w

end OverChart

namespace OverPoint

/-- Apply a morphism. -/
@[simps]
abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, p.hom ≫ f⟩

@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]

@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push (f ≫ g) = (p.push f).push g := by
  simp [push]

/-- Lifts to another object. -/
@[ext] structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : hom ≫ f = p.hom

attribute [reassoc (attr := simp)] Lift.fac

end OverPoint

end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Topos_OverPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points represented by maps from a family of objects

We collect some API for `OverPoint` and lifts along a morphism.
In particular induction on a point together with a lift.
-/

section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.OverPoint

universe u

variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}

variable (x : OverPoint A X)

/-- Canonical lift of an image. Use `induction x, t using Lift.induction`
to reduce a general lift to this form. -/
abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩

namespace Lift

variable {x} {f : Y ⟶ X} (t : x.Lift f)

abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩

@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac

@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl

@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl

@[elab_as_elim]
def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change g ≫ f = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩

/-- Map a lift through a triangle. -/
def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) : x.Lift i where
  hom := t.hom ≫ g
  fac := by rw [Category.assoc, w, t.fac]

@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).hom = t.hom ≫ g := rfl

@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : g ≫ i = f) :
    (t.post g w).up = t.up.push g := rfl

variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}

/-- Map a lift through a square. -/
def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := t.hom ≫ i
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]

@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = t.hom ≫ i := rfl

@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl

lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩

def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)

@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl

end Lift

end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_Et_Site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The small étale site, pointed

This is an `OverSite`: charts are étale schemes as in Mathlib's `X.Etale`
(repackaged lightly to avoid semireducible type equalities); points are
geometric points with values in algebraically closed fields.

Use `EtSite X` to construct the site. A lift `t : (EtSite X).ptOver U x` is
also written `t : x.Lift U.hom`, giving a geometric point `t.up` of
`U.left` with the very same field as `x`.
-/

section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- A point value field for the étale site. -/
structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]

attribute [instance] EtField.field EtField.closed

abbrev EtField.sp (k : EtField) := Sp k.carrier

end OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X

abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩

abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X

instance instCategoryEtChart (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory

abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Scheme_Stalk
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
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

/-- Stalk of the structure sheaf. Synonym to help performance. -/
def Os (x : X) : Type u := X.presheaf.stalk x

instance instCommRingOs (x : X) : CommRing (X.Os x) :=
  inferInstanceAs <| CommRing (X.presheaf.stalk x)

instance instIsLocalRingOs (x : X) : IsLocalRing (X.Os x) := by
  exact inferInstanceAs <| IsLocalRing (X.presheaf.stalk x)

/-- Germ of a regular function. -/
def germOs (U : X.Opens) (x : X) (hx : x ∈ U) : Γ(X, U) →+* X.Os x :=
  (X.presheaf.germ U x hx).hom

/-- Raw functions take values in the stalk. -/
abbrev Raw : Type u := (x : X) → X.Os x

/-- Regularity of a raw function at a point. -/
def RegAt (x : X) (s : X.Raw) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.germOs U y hy t

def RegOn (U : Set X) (s : X.Raw) : Prop :=
  ∀ x ∈ U, X.RegAt x s

open Classical in
/-- Raw function associated to a section; zero outside its domain. -/
def rawOf (U : X.Opens) (t : Γ(X, U)) : X.Raw :=
  fun x ↦ if h : x ∈ U then X.germOs U x h t else 0

variable {X} {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Stalk map. -/
def Hom.mapOs (x : X) : Y.Os (f x) →+* X.Os x :=
  (f.stalkMap x).hom

/-- Variant with specified target point (easier to rewrite). -/
def Hom.mapOs' (x : X) (y : Y) (h : f x = y) : Y.Os y →+* X.Os x :=
  h ▸ f.mapOs x

/-- Pullback of raw functions. -/
def Hom.rawMap : Y.Raw →+* X.Raw where
  toFun s x := f.mapOs x (s (f x))
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

namespace Hom

instance instIsLocalHomOsCoeContinuousMapCarrierCarrierCommRingCatHomTopCatBaseRingHomMapOs (x : X) : IsLocalHom (f.mapOs x) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom

instance instIsLocalHomOsRingHomMapOs' (x : X) (y : Y) (h : f x = y) : IsLocalHom (f.mapOs' x y h) := by
  subst y
  exact inferInstanceAs <| IsLocalHom (f.mapOs x)

lemma mapOs_germOs (U : Y.Opens) (x : X) (hx : f x ∈ U) (s : Γ(Y, U)) :
    f.mapOs x (Y.germOs U _ hx s) = X.germOs (f ⁻¹ᵁ U) x hx (f.app U s) :=
  f.germ_stalkMap_apply U x hx s

lemma rawMap_apply (s : Y.Raw) (x : X) :
    f.rawMap s x = f.mapOs x (s (f x)) := rfl

lemma comp_mapOs (x : X) :
    (f ≫ g).mapOs x = (f.mapOs x).comp (g.mapOs (f x)) :=
  CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)

@[simp] lemma comp_rawMap : (f ≫ g).rawMap = f.rawMap.comp g.rawMap := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (f.comp_mapOs g x) _

end Hom

variable (X)

lemma germOs_res {U V : X.Opens} (i : U ⟶ V) (x : X) (hx : x ∈ U) (s : Γ(X, V)) :
    X.germOs U x hx (X.presheaf.map i.op s) =
      X.germOs V x (i.le hx) s :=
  X.presheaf.germ_res_apply i x hx s

lemma exists_germOs_eq {x : X} (a : X.Os x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)), X.germOs U x hx s = a :=
  X.presheaf.exists_germ_eq a

lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    X.rawOf U t x = X.germOs U x hx t := OAI.dite_eq_left hx

lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : X.RegOn U (X.rawOf U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ X.rawOf_apply t hy⟩

lemma germOs_ext {U : X.Opens} {s t : Γ(X, U)}
    (h : ∀ y hy, X.germOs U y hy s = X.germOs U y hy t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf U s t h

lemma exists_regAt {x : X} (a : X.Os x) : ∃ s : X.Raw, X.RegAt x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.exists_germOs_eq a
  exact ⟨_, X.regOn_rawOf U t x hx, X.rawOf_apply t hx⟩

variable {X} {x : X} {s t : X.Raw}

lemma RegAt.eventually (h : X.RegAt x s) : ∀ᶠ y in 𝓝 x, X.RegAt y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩

lemma RegAt.exists_mem (h : X.RegAt x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.germOs U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, op⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, op⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.germOs_res i y hy a).symm⟩

lemma RegAt.eventuallyEq (hs : X.RegAt x s) (ht : X.RegAt x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.germOs_res i y hy, ← X.germOs_res j y hy, h']

lemma RegOn.exists_section {U : X.Opens} (h : X.RegOn U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.germOs U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦
    le_iSup V (⟨y,hy⟩ : U) (hx ⟨y,hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply X.germOs_ext
    intro z hz
    refine (X.germOs_res (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.germOs_res (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let x : U := ⟨y,hy⟩
  erw [← X.germOs_res (i x) y (hx x)]
  exact (congrArg _ (ha x)).trans (hb x y _).symm

def RegOn.sectionOf {U : X.Opens} (h : X.RegOn U s) : Γ(X, U) :=
  h.exists_section.choose

@[simp]
lemma RegOn.germOs_sectionOf {U : X.Opens} (h : X.RegOn U s) (y : X) (hy : y ∈ U) :
    X.germOs U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy

lemma RegAt.map (x : X) {s : Y.Raw} (h : Y.RegAt (f x) s) : X.RegAt x (f.rawMap s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [f.rawMap_apply, ha (f y) hy]
    erw [f.mapOs_germOs]⟩

lemma RegAt.exists_regOn (h : X.RegAt x s) : ∃ U : X.Opens, x ∈ U ∧ X.RegOn U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩

lemma RegAt.exists₂ (hs : X.RegAt x s) (ht : X.RegAt x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.germOs U y hy a) ∧ ∀ y hy, t y = X.germOs U y hy b := by
  obtain ⟨U, hx, h, a, ha⟩ := hs.exists_mem ht.eventually
  have h : X.RegOn U t := h
  exact ⟨U, hx, a, h.sectionOf, ha, fun y hy ↦ (h.germOs_sectionOf y hy).symm⟩

variable {U : Set X}

lemma RegAt.mul (hs : X.RegAt x s) (ht : X.RegAt x t) : X.RegAt x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  exact ⟨V, hx, a * b, fun y hy ↦ by rw [Pi.mul_apply, ha y hy, hb y hy, map_mul]⟩

variable (X)

@[simp] lemma regAt_zero (x : X) : X.RegAt x 0 :=
  ⟨⊤, trivial, 0, fun _ _ ↦ (map_zero _).symm⟩

@[simp] lemma regAt_one (x : X) : X.RegAt x 1 :=
  ⟨⊤, trivial, 1, fun _ _ ↦ (map_one _).symm⟩

@[simp] lemma regOn_zero (U : Set X) : X.RegOn U 0 := fun y _ ↦ X.regAt_zero y

@[simp] lemma regOn_one (U : Set X) : X.RegOn U 1 := fun y _ ↦ X.regAt_one y

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Point_Local
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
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

namespace Scheme

lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] : Function.Injective (f.pt : X.pt A → _) :=
  fun _ _ h => pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)

/-- The tautological local point at y, valued in its stalk. -/
def ptOs (X : Scheme.{u}) (y : X) : X.pt (X.Os y) := ⟨X.fromSpecStalk y⟩

instance instMonoHomOsPtOs (y : X) : Mono (X.ptOs y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))

lemma ptOs_map_injective (y : X) :
    Function.Injective ((X.ptOs y).map : (X.Os y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (X.ptOs y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this

lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    f.pt (X.ptOs x) = (Y.ptOs (f x)).map (f.mapOs x) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- Support of a point valued in a local ring. -/
def support (x : X.pt A) : X := x.hom (IsLocalRing.closedPoint A)

@[simp] lemma support_pt (f : X ⟶ Y) (x : X.pt A) :
    (f.pt x).support = f x.support := rfl

@[simp] lemma support_ptOs (y : X) : (X.ptOs y).support = y :=
  fromSpecStalk_closedPoint

lemma specializes_support (x : X.pt A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous

/-- Evaluation on the stalk. -/
def evalOs (x : X.pt A) : X.Os x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

instance instIsLocalHomOsSupportRingHomEvalOs (x : X.pt A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom


/-- Evaluation at a specified stalk, mitigating casts. -/
def evalOs' (x : X.pt A) (y : X) (h : x.support = y) : X.Os y →+* A :=
  h ▸ x.evalOs

lemma evalOs'_rfl (x : X.pt A) : x.evalOs' _ rfl = x.evalOs := rfl

instance instIsLocalHomOsRingHomEvalOs' (x : X.pt A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y; rw [evalOs'_rfl]; infer_instance

@[simp] lemma ptOs_map_evalOs (x : X.pt A) :
    (X.ptOs x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)

@[simp] lemma ptOs_map_evalOs' (x : X.pt A) (y : X) (h : x.support = y) :
    (X.ptOs y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x

@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.Os y →+* A)
    (h : ((X.ptOs y).map f).support = y) :
    ((X.ptOs y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)

@[simp] lemma evalOs'_ptOs (y : X) :
    (X.ptOs y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)

lemma evalOs'_pt (f : X ⟶ Y) (x : X.pt A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (f.pt x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (f.mapOs' y z k) := by
  subst y z
  change (f.pt x).evalOs = x.evalOs.comp (f.mapOs x.support)
  apply ptOs_map_injective
  calc
    _ = f.pt x := ptOs_map_evalOs _
    _ = f.pt ((X.ptOs x.support).map x.evalOs) := congrArg f.pt (ptOs_map_evalOs x).symm
    _ = (f.pt (X.ptOs x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Y.ptOs (f x.support)).map (f.mapOs x.support)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _

/-- Evaluation of raw functions. -/
def eval (x : X.pt A) : X.Raw →+* A :=
  x.evalOs.comp (Pi.evalRingHom X.Os x.support)

lemma eval_def' (x : X.pt A) (y : X) (h : x.support = y) (s : X.Raw) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl

lemma eval_congr (x : X.pt A) {s t : X.Raw} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

lemma eval_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).eval s = x.eval (f.rawMap s) := by
  rw [eval_def' (f.pt x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl

@[simp] lemma eval_ptOs (y : X) (s : X.Raw) : (X.ptOs y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]

/-- Lift along an open immersion. -/
def lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Y.pt A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩

@[simp] lemma pt_lift (x : X.pt A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : f.pt (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)

lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : X.pt A) :
    x ∈ Set.range f.pt ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩

end pt

lemma Hom.ext_ptOs (f g : X ⟶ Y) (h : ∀ x : X, f.pt (X.ptOs x) = g.pt (X.ptOs x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine Hom.ext (by ext x; exact hb x) fun U => ?_
  ext s
  apply X.germOs_ext
  intro x hx
  rw [ConcreteCategory.comp_apply, X.germOs_res]
  have h' : f x ∈ U := by rw [hb]; exact hx
  let t := Y.rawOf U s
  have H : (f.pt (X.ptOs x)).eval t = (g.pt (X.ptOs x)).eval t := by rw [h]
  change g x ∈ U at hx
  dsimp only [t] at H
  rw [pt.eval_pt, pt.eval_pt, pt.eval_ptOs, pt.eval_ptOs, Hom.rawMap_apply,
    Hom.rawMap_apply, Y.rawOf_apply s h', Y.rawOf_apply s hx,
    Hom.mapOs_germOs, Hom.mapOs_germOs] at H
  exact H

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Sp

/-- Raw function on affine space defined by an element of its ring. -/
def raw : R →+* (Sp R).Raw :=
  RingHom.pi fun x => ((Sp R).ptOs x).toRingHom

lemma raw_apply (r : R) (x : Sp R) :
    raw r x = ((Sp R).ptOs x).toRingHom r := rfl

/-- Global section defined by an element of R, via ΓSpecIso. -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).germOs ⊤ x trivial (global r) := by
  let φ := ((Sp R).germOs ⊤ x trivial).comp global.toRingHom
  have h : (Sp R).ptOs x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl

lemma regAt_raw (r : R) (x : Sp R) : (Sp R).RegAt x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩

@[simp] lemma eval_raw [IsLocalRing A] (x : (Sp R).pt A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = (((Sp R).ptOs x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl

end Sp

namespace Scheme.Hom

/-- Pull back elements of the affine coordinate ring as raw functions. -/
def spCoord (f : X ⟶ Sp R) : R →+* X.Raw :=
  f.rawMap.comp Sp.raw

@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : X.pt A) :
    x.eval (f.spCoord r) = (f.pt x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)

lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    f.spCoord r x = (f.pt (X.ptOs x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)

lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    X.toSpecΓ.spCoord s x = X.germOs ⊤ x trivial s := by
  have h : X.toSpecΓ.pt (X.ptOs x) = Sp.pt (X.germOs ⊤ x trivial) :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Deep_ProjectiveLine_Global
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global sections and functor of points

Thin API to compute on global sections via unbundled points of schemes.
* `Sp.adj`: adjunction for affine schemes.
* `x.evalΓ`: evaluation of global sections at a point.
* `f.unitMap`: pullback of global units.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]

namespace Sp

@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r

@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x

/-- Γ-Sp adjunction with unbundled rings. -/
def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))

lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl

lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = X.toSpecΓ ≫ map f := rfl

@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl

@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]

@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]

lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj (f ≫ g) r = f.appTop (adj g r) := rfl

@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]

@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm

lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]

end Sp

namespace Scheme.pt

/-- Evaluation on global sections at a point. -/
def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom

lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl

@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)

lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl

@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl

@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]

@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]

variable [IsLocalRing A]

@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)

lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']

end Scheme.pt

namespace Scheme.Hom

/-- Pullback of global units. -/
def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom

@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl

@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl

@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    (f ≫ g).unitMap u = f.unitMap (g.unitMap u) := rfl

end Scheme.Hom

namespace Scheme.pt

/-- Evaluation of global units at a point. -/
def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom

@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl

@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)

end Scheme.pt

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Fields_Core
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-! ## Change of base -/

/-! ## Algebraic closure -/

/-- Relative algebraic closure in the ambient field. -/
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E

theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2

instance instIsAlgClosedSubtypeMemAcl (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

/-- Like `IsAlgClosed.of_ringEquiv`, without universe constraint. -/
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

variable {I : Type u} {a : I → E}

theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    #I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)

theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg

theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)

/-! ## Independence criteria and bases -/

theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

/-! ## Changing generators -/

end IntermediateField
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_adj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_global _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.pt_lift _root_.AlgebraicGeometry.Scheme.pt.support_pt _root_.AlgebraicGeometry.Scheme.pt.toRingHom_pt_toSpecΓ _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.eval_raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The topology on complex points

We put on `X.pt ℂ` (for every scheme `X`, considered absolutely) the final topology from
all affine test schemes mapping to X. For an affine test `Sp R` we use the usual topology
of pointwise convergence. Thus functoriality doesn't require any finiteness hypotheses.

In particular we have the relative complex point space `π.An s`, the fiber over
`s : S.pt ℂ` in case of a scheme `π : X ⟶ S`, with its subspace topology.
-/

section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry

variable {X Y Z S S' : Scheme.{0}}

namespace Scheme.pt

/-- Auxiliary: pointwise convergence for affine scheme points. -/
abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance

/-- The analytic topology on complex points. -/
instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)

theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom

theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]

end Scheme.pt

@[fun_prop]
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((g ≫ f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)

namespace Sp

variable (R : Type) [CommRing R]

theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)

theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous

end Sp

namespace Scheme.Hom

/-- The analytic space of complex points above `s`. -/
abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

/-- Induced map on analytifications; `an` and `anSq` are common specializations. -/
def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩

section Square

variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')

@[simp]
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _

variable (k : S ⟶ S') (w : f ≫ π' = π ≫ k) (hs : k.pt s = s')

/-- Map on analytifications induced by a commutative square. -/
def anSq (w : f ≫ π' = π ≫ k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])

@[simp]
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_anSq : Continuous (f.anSq k w hs) :=
  f.continuous_anOf _

end Square

section Triangle

variable {π' : Y ⟶ S} (w : f ≫ π' = π)

/-- Map on analytifications for an S-morphism. -/
def an (w : f ≫ π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])

@[simp]
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl

@[fun_prop]
theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _

end Triangle

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_HolRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local holomorphic operations

A holomorphic ring (here always local) is a complex algebra with residue map to ℂ,
equipped with operations of germs of holomorphic functions about the value of each
finite tuple. We take joint operations of all arities, including arity zero. They
must be compatible with composition as germs and agree with the ring operations.

The class `HolRing` and its morphisms let us use universal properties of analytic
stalks, even for nonreduced schemes and with many relative morphisms. `HolRing.op`
is total, with value defined to be zero outside the meaningful domain.
-/

section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

class HolRing (A : Type*) [CommRing A] [Algebra ℂ A] where
  /-- Value at the closed point. -/
  value : A →ₐ[ℂ] ℂ
  /-- Apply a holomorphic function to a finite tuple. -/
  op {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) : A
  op_undefined {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : ¬AnalyticAt ℂ f (value ∘ v)) :
    op f v = 0
  value_op {ι : Type} [Fintype ι] {f} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) :
    value (op f v) = f (value ∘ v)
  op_congr {ι : Type} [Fintype ι] {f g} {v : ι → A}
      (h : f =ᶠ[𝓝 (value ∘ v)] g) : op f v = op g v
  op_const {ι : Type} [Fintype ι] (c : ℂ) (v : ι → A) :
    op (fun _ => c) v = algebraMap ℂ A c
  op_coord {ι : Type} [Fintype ι] (i : ι) (v : ι → A) :
    op (fun z => z i) v = v i
  op_add {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z + g z) v = op f v + op g v
  op_mul {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℂ} {v : ι → A}
      (hf : AnalyticAt ℂ f (value ∘ v)) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f z * g z) v = op f v * op g v
  op_comp {ι κ : Type} [Fintype ι] [Fintype κ]
      {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)} {v : ι → A}
      (hf : AnalyticAt ℂ f (g (value ∘ v))) (hg : AnalyticAt ℂ g (value ∘ v)) :
    op (fun z => f (g z)) v = op f (fun j => op (fun z => g z j) v)

namespace HolRing

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] [HolRing A] [HolRing B] [HolRing C]
  {ι κ : Type} [Fintype ι] [Fintype κ]

attribute [simp] op_const op_coord

theorem analyticAt_coord {z : ι → ℂ} (i : ι) :
    AnalyticAt ℂ (fun v => v i) z :=
  (analyticAt_pi_iff (Fm := fun (_ : ι) => ℂ) (f := fun j (v : ι → ℂ) => v j)).mp analyticAt_id i

theorem isUnit_iff {x : A} : IsUnit x ↔ value x ≠ 0 := by
  refine ⟨fun hx => (hx.map value).ne_zero, fun h => isUnit_iff_exists_inv.mpr ?_⟩
  let v : Unit → A := fun _ => x
  refine ⟨op (fun z => (z ())⁻¹) v, ?_⟩
  have ha := analyticAt_coord (z := value ∘ v) ()
  have hb : AnalyticAt ℂ (fun z => (z ())⁻¹) (value ∘ v) := ha.inv h
  have he : (fun z => z () * (z ())⁻¹) =ᶠ[𝓝 (value ∘ v)] fun _ => (1 : ℂ) :=
    (ha.continuousAt.eventually_ne h).mono fun _ hz => mul_inv_cancel₀ hz
  simpa [op_mul ha hb] using op_congr he

theorem isLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    IsLocalRing A := by
  let := (value (A := A)).toRingHom.domain_nontrivial
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rw [isUnit_iff, isUnit_iff]
  by_cases h : value x = 0
  · right; rw [map_sub, h, sub_zero, map_one]; exact one_ne_zero
  · exact Or.inl h

/-- Morphism of holomorphic rings. -/
structure Hom (A B : Type*) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [HolRing A] [HolRing B] extends A →ₐ[ℂ] B where
  value' (x : A) : value (toAlgHom x) = value x
  op' {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A) :
    toAlgHom (op f v) = op f (fun i => toAlgHom (v i))

namespace Hom

theorem toAlgHom_injective : Function.Injective (toAlgHom (A := A) (B := B)) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl

instance instFunLike : FunLike (Hom A B) A B where
  coe φ := φ.toAlgHom
  coe_injective := DFunLike.coe_injective.comp toAlgHom_injective

@[ext]
theorem ext {φ ψ : Hom A B} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h

@[simp]
theorem coe_toAlgHom (φ : Hom A B) : (φ.toAlgHom : A → B) = φ := rfl

@[simp]
theorem value_apply (φ : Hom A B) (x : A) : value (φ x) = value x := φ.value' x

@[simp]
theorem map_op (φ : Hom A B) (f : (ι → ℂ) → ℂ) (v : ι → A) :
    φ (op f v) = op f (fun i => φ (v i)) := φ.op' f v

def id (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A A where
  toAlgHom := .id _ _
  value' _ := rfl
  op' _ _ := rfl

@[simp]
theorem id_apply (x : A) : id A x = x := rfl

def comp (φ : Hom B C) (ψ : Hom A B) : Hom A C where
  toAlgHom := φ.toAlgHom.comp ψ.toAlgHom
  value' _ := by simp
  op' _ _ := by simp

@[simp]
theorem comp_apply (φ : Hom B C) (ψ : Hom A B) (x : A) :
    φ.comp ψ x = φ (ψ x) := rfl

/-- Create a morphism from an algebra hom by proving `op`-compatibility on the domain. -/
def ofAlgHom (φ : A →ₐ[ℂ] B) (hv : ∀ x, value (φ x) = value x)
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (v : ι → A),
      AnalyticAt ℂ f (value ∘ v) → φ (op f v) = op f (φ ∘ v)) : Hom A B where
  toAlgHom := φ
  value' := hv
  op' f v := by
    by_cases h : AnalyticAt ℂ f (value ∘ v)
    · exact ho f v h
    · rw [op_undefined h, map_zero, op_undefined]
      simpa only [Function.comp_def, hv] using h

end Hom

open scoped Classical in
instance : HolRing ℂ where
  value := AlgHom.id ℂ ℂ
  op f v := if AnalyticAt ℂ f v then f v else 0
  op_undefined h := ite_eq_right h
  value_op h := ite_eq_left h
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f v
    · rw [ite_eq_left hf, ite_eq_left (hf.congr h)]
      exact h.eq_of_nhds
    · rw [ite_eq_right hf, ite_eq_right]
      exact fun hg => hf (hg.congr h.symm)
  op_const c v := ite_eq_left analyticAt_const
  op_coord i v := ite_eq_left (analyticAt_coord i)
  op_add hf hg := by
    simp at hf hg
    rw [ite_eq_left hf, ite_eq_left hg, ite_eq_left]
    exact hf.add hg
  op_mul hf hg := by
    simp at hf hg
    rw [ite_eq_left hf, ite_eq_left hg, ite_eq_left]
    exact hf.mul hg
  op_comp := by
    intro ι κ _ _ f g v hf hg
    simp at hf hg
    have hh (j : κ) : AnalyticAt ℂ (fun z => g z j) v := (analyticAt_coord j).fun_comp hg
    simp only [ite_eq_left (hh _)]
    rw [ite_eq_left, ite_eq_left hf]
    exact hf.fun_comp hg

@[simp]
theorem value_complex (z : ℂ) : value z = z := rfl

theorem op_complex {f : (ι → ℂ) → ℂ} {v : ι → ℂ} (hf : AnalyticAt ℂ f v) :
    op f v = f v :=
  value_op (v := v) hf

/-- Residue morphism. -/
def residue (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] : Hom A ℂ :=
  Hom.ofAlgHom value (fun _ => rfl)
    (fun _ _ hf => (value_op hf).trans (op_complex hf).symm)

@[simp]
theorem residue_apply (a : A) : residue A a = value a := rfl

end HolRing

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Henselian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Henselianity of holomorphic rings

A simple root of a complex polynomial is analytic in the coefficients, by
implicit function. This analytic identity transfers to any holomorphic ring.
-/

noncomputable section

open Filter Topology
open scoped Polynomial ContDiff

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing

variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  {ι : Type} [Fintype ι]

theorem op_sum {J : Type*} {s : Finset J} {f : J → (ι → ℂ) → ℂ} {v : ι → A}
    (hf : ∀ j ∈ s, AnalyticAt ℂ (f j) (value ∘ v)) :
    op (fun z => ∑ j ∈ s, f j z) v = ∑ j ∈ s, op (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    have hs := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    simp only [Finset.sum_insert h]
    rw [op_add (hf j (Finset.mem_insert_self ..)) (Finset.analyticAt_fun_sum s hs), ih hs]

theorem op_pow {f : (ι → ℂ) → ℂ} {v : ι → A} (hf : AnalyticAt ℂ f (value ∘ v)) (n : ℕ) :
    op (fun z => f z ^ n) v = op f v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    rw [op_mul (f := fun z => f z ^ n) (hf.pow _) hf, ih]

theorem implicit_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : E × ℂ → ℂ} {p : E} {a b : ℂ} (h : AnalyticAt ℂ f (p,a)) (hz : f (p,a) = 0)
    (hd : HasDerivAt (fun t => f (p,t)) b a) (hb : b ≠ 0) :
    ∃ g, AnalyticAt ℂ g p ∧ g p = a ∧ ∀ᶠ x in 𝓝 p, f (x,g x) = 0 := by
  have hi : (fderiv ℂ f (p,a) ∘L .inr ℂ E ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right p a)).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 b hb), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction pn hi).analyticAt,
    hc.implicitFunction_apply_self pn hi, (hc.eventually_apply_implicitFunction pn hi).mono
      fun _ he => he.trans hz⟩

theorem lift_root (P : A[X]) (a : ℂ)
    (ha : (P.map value.toRingHom).eval a = 0)
    (hd : (P.map value.toRingHom).derivative.eval a ≠ 0) :
    ∃ x, P.eval x = 0 ∧ value x = a := by
  let J := Fin (P.natDegree + 1)
  let v : J → A := fun i => P.coeff i
  let p := value ∘ v
  let f : (J → ℂ) × ℂ → ℂ := fun z => ∑ i : J, z.1 i * z.2 ^ (i : ℕ)
  have hf : AnalyticAt ℂ f (p,a) :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      ((analyticAt_coord i).comp analyticAt_fst).mul (analyticAt_snd.pow _)
  have hpa (t) : f (p,t) = (P.map value.toRingHom).eval t := by
    rw [← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    rfl
  obtain ⟨g,hg,hga,he⟩ := implicit_root hf ((hpa a).trans ha)
    (by simp only [hpa]; exact Polynomial.hasDerivAt ..) hd
  refine ⟨op g v, ?_, (value_op hg).trans hga⟩
  rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have hz := op_congr (v := v) (f := fun z => f (z,g z)) (g := fun _ => 0) he
  dsimp only [f] at hz
  rw [op_const, map_zero,
    op_sum (f := fun i z => z i * g z ^ (i : ℕ)) (fun i _ => (analyticAt_coord i).mul (hg.pow _))] at hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hz
  rw [op_mul (g := fun z => g z ^ (i : ℕ)) (analyticAt_coord i) (hg.pow _), op_coord, op_pow hg]

theorem mem_maximalIdeal_iff [IsLocalRing A] (x : A) :
    x ∈ IsLocalRing.maximalIdeal A ↔ value x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_ne_iff]

theorem henselianLocalRing (A : Type*) [CommRing A] [Algebra ℂ A] [HolRing A] :
    HenselianLocalRing A := by
  have := isLocalRing A
  constructor
  intro P _ a ha hd
  obtain ⟨x,hx,e⟩ := lift_root P (value.toRingHom a)
    (by rw [Polynomial.eval_map_apply]; exact (mem_maximalIdeal_iff _).mp ha)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact isUnit_iff.mp hd)
  exact ⟨x,hx, (mem_maximalIdeal_iff _).mpr (by rw [map_sub, sub_eq_zero]; exact e)⟩

end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_HolFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Germs in a family of holomorphic rings

This single construction will supply rings of holomorphic function germs,
free holomorphic rings (using the indiscrete topology), and a trick to
prove persistence of identities between holomorphic expressions.
-/

section

noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Analytic.HolRing

variable {T : Type*} [TopologicalSpace T]

/-- Given holomorphic rings `A t` indexed by points of a space, choose an algebra of
admissible families, with value continuous at x and satisfying a stability property:
if scalar holomorphic f is defined near the value of an admissible tuple at x,
applying f on each fiber gives an admissible family.

Admissibility at points other than x isn't needed. -/
structure Family (A : T → Type*) [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] (x : T) where
  allowed : Subalgebra ℂ (∀ t, A t)
  cont (u) (h : u ∈ allowed) : ContinuousAt (fun t => value (u t)) x
  op_mem {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → ∀ t, A t)
      (h : ∀ i, u i ∈ allowed)
      (hf : AnalyticAt ℂ f (fun i => value (u i x))) :
    (fun t => op f (fun i => u i t)) ∈ allowed

namespace Family

variable {A : T → Type*} [∀ t, CommRing (A t)] [∀ t, Algebra ℂ (A t)]
    [∀ t, HolRing (A t)] {x : T} (F : Family A x)

def nullIdeal : Ideal F.allowed where
  carrier := {u | ∀ᶠ t in 𝓝 x, u.1 t = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro u v hu hv
    exact (Eventually.and hu hv).mono fun _ h => add_eq_zero_iff_eq_neg.mpr
      (by rw [h.1, h.2, neg_zero])
  smul_mem' c u hu := Eventually.mono hu fun _ h => mul_eq_zero_of_right _ h

def Stalk := F.allowed ⧸ F.nullIdeal

instance instCommRingStalk : CommRing F.Stalk := inferInstanceAs (CommRing (_ ⧸ F.nullIdeal))
instance instAlgebraComplexStalk : Algebra ℂ F.Stalk := inferInstanceAs (Algebra ℂ (_ ⧸ F.nullIdeal))

def germ : F.allowed →ₐ[ℂ] F.Stalk := Ideal.Quotient.mkₐ _ _

theorem germ_surjective : Function.Surjective F.germ :=
  Ideal.Quotient.mkₐ_surjective _ _

def repr (a : F.Stalk) : F.allowed := (F.germ_surjective a).choose

@[simp]
theorem germ_repr (a : F.Stalk) : F.germ (F.repr a) = a :=
  (F.germ_surjective a).choose_spec

theorem germ_eq_iff {u v : F.allowed} :
    F.germ u = F.germ v ↔ ∀ᶠ t in 𝓝 x, u.1 t = v.1 t := by
  refine Ideal.Quotient.eq.trans ?_
  change (∀ᶠ t in 𝓝 x, u.1 t - v.1 t = 0) ↔ _
  simp only [sub_eq_zero]

def lift {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0) :
    F.Stalk →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ φ h

@[simp]
theorem lift_germ {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : F.allowed →ₐ[ℂ] B) (h) (u : F.allowed) : F.lift φ h (F.germ u) = φ u :=
  rfl

def atCenter : F.Stalk →ₐ[ℂ] A x :=
  F.lift ((Pi.evalAlgHom _ _ x).comp F.allowed.val) (fun _ h => h.self_of_nhds)

@[simp]
theorem atCenter_germ (u : F.allowed) : F.atCenter (F.germ u) = u.1 x := rfl

def res : F.Stalk →ₐ[ℂ] ℂ := value.comp F.atCenter

@[simp]
theorem res_germ (u : F.allowed) : F.res (F.germ u) = value (u.1 x) := rfl

section Represents

def valAt (t : T) (a : F.Stalk) : A t := (F.repr a).1 t

theorem ext_eventually {a b : F.Stalk} (h : ∀ᶠ t in 𝓝 x, F.valAt t a = F.valAt t b) :
    a = b := by simpa using F.germ_eq_iff.mpr h

theorem valAt_germ (u : F.allowed) : ∀ᶠ t in 𝓝 x, F.valAt t (F.germ u) = u.1 t :=
  F.germ_eq_iff.mp (F.germ_repr _)

theorem valAt_center (a : F.Stalk) : F.valAt x a = F.atCenter a :=
  congrArg F.atCenter (F.germ_repr a)

theorem value_valAt_center (a : F.Stalk) : value (F.valAt x a) = F.res a :=
  congrArg value (F.valAt_center a)

theorem valAt_add (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a + b) = F.valAt t a + F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a + F.repr b)).mp (by simp)

theorem valAt_mul (a b : F.Stalk) :
    ∀ᶠ t in 𝓝 x, F.valAt t (a * b) = F.valAt t a * F.valAt t b :=
  (F.germ_eq_iff (v := F.repr a * F.repr b)).mp (by simp)

theorem valAt_algebraMap (c : ℂ) :
    ∀ᶠ t in 𝓝 x, F.valAt t (algebraMap ℂ _ c) = algebraMap ℂ _ c :=
  (F.germ_eq_iff (v := algebraMap ℂ _ c)).mp (by simp)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem tendsto_value_valAt (v : ι → F.Stalk) :
    Tendsto (fun t => value ∘ (F.valAt t ∘ v)) (𝓝 x) (𝓝 (F.res ∘ v)) := by
  rw [tendsto_pi_nhds]
  intro i
  dsimp only [Function.comp_apply]
  rw [← F.value_valAt_center]
  exact F.cont _ (F.repr (v i)).2

theorem eventually_analyticAt {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, AnalyticAt ℂ f (value ∘ (F.valAt t ∘ v)) :=
  (F.tendsto_value_valAt v).eventually hf.eventually_analyticAt

open scoped Classical in
def germOp (f : (ι → ℂ) → ℂ) (v : ι → F.Stalk) : F.Stalk :=
  if hf : AnalyticAt ℂ f (F.res ∘ v) then
    F.germ ⟨(fun t => op f (F.valAt t ∘ v)), F.op_mem f
      (fun i t => F.valAt t (v i)) (fun i => (F.repr (v i)).2)
      (by simp only [value_valAt_center]; exact hf)⟩
  else 0

theorem valAt_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (F.germOp f v) = op f (F.valAt t ∘ v) := by
  rw [germOp, dite_eq_left hf]
  exact F.valAt_germ _

theorem res_germOp {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (F.res ∘ v)) :
    F.res (F.germOp f v) = f (F.res ∘ v) := by
  rw [← F.value_valAt_center, (F.valAt_germOp hf).self_of_nhds,
    value_op (F.eventually_analyticAt hf).self_of_nhds]
  exact congrArg f (funext fun i => F.value_valAt_center (v i))

end Represents

instance instStalk : HolRing F.Stalk where
  value := F.res
  op := F.germOp
  op_undefined h := dite_eq_right h
  value_op := F.res_germOp
  op_congr := by
    intro ι _ f g v h
    by_cases hf : AnalyticAt ℂ f (F.res ∘ v)
    · apply F.ext_eventually
      filter_upwards [F.valAt_germOp hf, F.valAt_germOp (hf.congr h),
        (F.tendsto_value_valAt v).eventually (eventually_eventually_nhds.mpr h)] with _ e e' H
      rw [e, e']
      exact op_congr H
    · have hg : ¬AnalyticAt ℂ g (F.res ∘ v) := fun hg => hf (hg.congr h.symm)
      simp only [germOp, dite_eq_right hf, dite_eq_right hg]
  op_const c v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_algebraMap c,
      F.valAt_germOp (f := fun _ => c) (v := v) analyticAt_const] with _ h e
    rw [e, h, op_const]
  op_coord i v := by
    apply F.ext_eventually
    filter_upwards [F.valAt_germOp (v := v) (analyticAt_coord i)] with _ e
    rw [e, op_coord]; rfl
  op_add := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z + g z) (F.res ∘ v) := hf.add hg
    filter_upwards [F.valAt_germOp ha, F.valAt_add (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_add f' g']
  op_mul := by
    intro ι _ f g v hf hg
    apply F.ext_eventually
    have ha : AnalyticAt ℂ (fun z => f z * g z) (F.res ∘ v) := hf.mul hg
    filter_upwards [F.valAt_germOp ha, F.valAt_mul (F.germOp f v) (F.germOp g v),
      F.valAt_germOp hf, F.valAt_germOp hg, F.eventually_analyticAt hf,
      F.eventually_analyticAt hg] with _ a b c d f' g'
    rw [a, b, c, d, op_mul f' g']
  op_comp := by
    intro ι κ _ _ f g v hf hg
    apply F.ext_eventually
    let b : κ → F.Stalk := fun j => F.germOp (fun z => g z j) v
    change ∀ᶠ t in 𝓝 x, _ = F.valAt t (F.germOp f b)
    have hj (j : κ) : AnalyticAt ℂ (fun z => g z j) (F.res ∘ v) :=
      (analyticAt_coord j).fun_comp hg
    have hb : AnalyticAt ℂ f (F.res ∘ b) := by
      rw [show F.res ∘ b = g (F.res ∘ v) from funext fun j => F.res_germOp (hj j)]
      exact hf
    filter_upwards [F.valAt_germOp (hf.fun_comp hg), F.valAt_germOp hb,
      eventually_all.mpr (fun j => F.valAt_germOp (hj j)),
      (F.tendsto_value_valAt v).eventually hg.eventually_analyticAt,
      (hg.continuousAt.tendsto.comp (F.tendsto_value_valAt v)).eventually
        hf.eventually_analyticAt] with t e e' h hg' hf'
    rw [e, e', show F.valAt t ∘ b =
      (fun j => op (fun z => g z j) (F.valAt t ∘ v)) from funext h]
    exact op_comp hf' hg'

@[simp]
theorem value_germ (u : F.allowed) : value (F.germ u) = value (u.1 x) := rfl

variable {ι : Type} [Fintype ι]

theorem valAt_op {f : (ι → ℂ) → ℂ} {v : ι → F.Stalk}
    (hf : AnalyticAt ℂ f (value ∘ v)) :
    ∀ᶠ t in 𝓝 x, F.valAt t (op f v) = op f (F.valAt t ∘ v) :=
  F.valAt_germOp hf

theorem op_germ (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
    (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))) :
    op f (fun i => F.germ (u i)) =
      F.germ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ := by
  let b : F.allowed := ⟨_, F.op_mem f _ (fun i => (u i).2) hf⟩
  change _ = F.germ b
  apply F.ext_eventually
  filter_upwards [F.valAt_op (v := fun i => F.germ (u i)) hf, F.valAt_germ b,
    eventually_all.mpr (fun i => F.valAt_germ (u i))] with _ e e' h
  rw [e, e']
  exact congrArg (op f) (funext h)

def liftHom {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B)
    (h : ∀ u : F.allowed, (∀ᶠ t in 𝓝 x, u.1 t = 0) → φ u = 0)
    (hv : ∀ u, value (φ u) = value (u.1 x))
    (ho : ∀ {ι : Type} [Fintype ι] (f : (ι → ℂ) → ℂ) (u : ι → F.allowed)
      (hf : AnalyticAt ℂ f (fun i => value ((u i).1 x))),
      φ ⟨fun t => op f (fun i => (u i).1 t),
        F.op_mem f _ (fun i => (u i).2) hf⟩ = op f (φ ∘ u)) : Hom F.Stalk B :=
  .ofAlgHom (F.lift φ h)
    (by intro a; obtain ⟨u, rfl⟩ := F.germ_surjective a; exact hv u)
    (by
      intro _ _ f v hf
      let u := F.repr ∘ v
      have he : (fun i => F.germ (u i)) = v := funext fun _ => F.germ_repr _
      rw [← he] at hf ⊢
      rw [F.op_germ f u hf]
      exact ho f u hf)

@[simp]
theorem liftHom_germ {B : Type*} [CommRing B] [Algebra ℂ B] [HolRing B]
    (φ : F.allowed →ₐ[ℂ] B) (h hv ho) (u : F.allowed) :
    F.liftHom φ h hv ho (F.germ u) = φ u := rfl

end Family

end OAI.NumberTheory.Transcendence.Analytic.HolRing
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Analytic_Plots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Plot spaces

A small framework for complex and smooth manifolds used throughout the analytic geometry part
of the project. Following the idea of diffeology, equip a topological space with distinguished
germs of maps from model spaces (“plots”). We use **two** types of plot: smooth and holomorphic,
with the latter finer. A smooth map preserves smooth plots; a holomorphic map preserves **both**
kinds of plot. Always require continuity, and that regularity holds on a neighbourhood --
`SmoothAt` means smooth **near** a point, i.e. a single neighbourhood for all derivative orders;
`SmoothOn` similarly means smooth near a set.

This permits products, arbitrary subspaces, quotients and spaces of varying dimension in
addition to pure manifolds, with pullbacks along maps defined even just near a point. We'll
build differential forms in this generality. On manifolds we can just use charts, and on open
sets in model spaces we recover ordinary analysis (Mathlib's `ContDiff` and `AnalyticAt`).
The terminology “holomorphic” for more general plot structures does not imply that the
structure comes from analytic geometry, e.g. we make no claim of agreement of function
sheaves on singular complex spaces!

Main notions:

* `Plots X` typeclass defining `PlotAt` (`Cn` denotes coordinate space);
* `RegAt k f x`, `RegOn k f s`, also denoted `SmoothAt` etc. if regularity `k` is `.smooth`,
  and `HolAt` etc. if `.hol`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

/-- Coordinate space. -/
abbrev Cn (n : ℕ) := Fin n → ℂ

/-- Regularity. `.smooth ≤ .hol`. -/
inductive Reg where
| smooth
| hol
deriving DecidableEq

namespace Reg

instance instPartialOrder : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp

@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩

end Reg

variable {k l : Reg}

/-- Smooth on a neighbourhood (vector-space version). -/
def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}

protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h

protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h

protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt

protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2

protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1

lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)

lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ

end SmoothNear

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}

/-- Regularity in model spaces. -/
def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x

namespace ModelRegAt

protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he

protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf

protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const

protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id

variable [CompleteSpace F]

protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h

protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h

protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt

protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h

end ModelRegAt
end

/-- A space with specified smooth and holomorphic plots. See the module docstring. -/
class Plots (X : Type*) [TopologicalSpace X] where
  /-- A plot of regularity `k` near a point in `Cn n`. -/
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x

export Plots (PlotAt)

namespace Plots.PlotAt

alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias mono := Plots.mono
alias precomp := Plots.precomp

end Plots.PlotAt

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]

/-- A map between plot spaces, smooth or holomorphic near a point. -/
@[fun_prop]
def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t

/-- See `RegAt`. -/
scoped notation "SmoothAt" => RegAt Reg.smooth
/-- See `RegAt`. -/
scoped notation "HolAt" => RegAt Reg.hol

/-- Regular near a set. This is a condition on the germs at every point of the set,
not on the restriction. -/
def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x

/-- See `RegOn`. -/
scoped notation "SmoothOn" => RegOn Reg.smooth
/-- See `RegOn`. -/
scoped notation "HolOn" => RegOn Reg.hol

variable {f f' : X → Y} {x : X} {g : Y → Z}

namespace RegAt

protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h

protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1

lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp

lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp

protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩

lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)

protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')

protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)

@[fun_prop]
lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf

end RegAt

@[fun_prop]
lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩

@[fun_prop]
lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩


variable {s t : Set X} {u : Set Y}

namespace RegOn

protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt

protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)

protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le

end RegOn

lemma regOn_id : RegOn k id s := fun _ _ => regAt_id

/-! ## Initial structures -/

section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)

/-- Initial structure for a family of maps on local domains.
Usually `pr i` is continuous on an open `d i`. -/
@[implicit_reducible] def Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩

lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb

lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩

end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)

/-- Initial structure for a single map. -/
@[implicit_reducible] def Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)

lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)

lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)

lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt

end Induced

section Subtype

instance instPlotsSubtype {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val

lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))

@[fun_prop]
lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val

@[fun_prop]
lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf

end Subtype

/-! ## Products -/

instance instPlotsProd : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩

lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl

lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩

lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩

@[fun_prop]
lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh

@[fun_prop]
lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh

@[fun_prop]
lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩

section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}

instance instPlotsForall : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)

@[fun_prop]
lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)

lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh

lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩

lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i, RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩

@[fun_prop]
lemma RegAt.pi [Finite I] (hh : ∀ i, RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh

lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩

end Pi

/-! ## Standard structures on vector spaces -/

/-- The smooth plots are standard. -/
class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x

/-- Both kinds of plots are standard. -/
class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x

export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Structure on a real vector space where **all smooth plots** count as holomorphic.
This is not used as the structure on ℝ or ℂ. -/
@[implicit_reducible] def Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- Standard plots for a complex Banach space. -/
@[implicit_reducible] def Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp

instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }

end

instance instPlotsComplex : Plots ℂ := Plots.ofComplex ℂ

instance instIsHolModelComplex : IsHolModel ℂ := isHolModel_ofComplex ℂ

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]

lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol

instance instIsSmoothModelProd [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩

instance instIsHolModelProd [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩

section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]

instance instIsSmoothModelForall [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]

instance instIsHolModelForall [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm

end

/-! Thus `Cn` has the standard plots. A map from it to **any** space is regular
if and only if it is a plot. -/

lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)

alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn


lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))

lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt

section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}

lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))

lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h

end

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Analytic_Models
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Model spaces

Between standard finite-dimensional spaces, plot-regularity is equivalent to the standard
notion of smoothness (throughout: **on a neighbourhood**) or holomorphy. Also, regularity of
algebraic operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

variable {k : Reg}

/-- A splitting of a real vector space through complex coordinate space. -/
structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x

attribute [simp] CnSplit.proj_inc

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}

section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]

@[fun_prop]
lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

@[fun_prop]
lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

end Smooth

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]

lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))

lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt

@[fun_prop]
lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

@[fun_prop]
lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

end Model


/-! ## Algebra operations

These classes allow using e.g. `RegAt.add` uniformly for real smooth addition, complex analytic
addition, or even group laws on manifolds.
-/

class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y

class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y

class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}

namespace RegAt

variable {f g : X → Y}

@[fun_prop]
protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)

@[fun_prop]
protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)

@[fun_prop]
protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf

@[fun_prop]
protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

@[fun_prop]
protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

@[fun_prop]
protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

@[fun_prop]
protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RegAt

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]

section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]

instance instRegAdd : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd

instance instRegMul : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd

end Complex

end

instance instRegInv₀Complex : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt

@[fun_prop]
lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_HolOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic function germs

`HolOs x` is the local ring of germs of `HolAt` scalar functions on a plot
space. On complex manifolds this is the usual analytic local ring via charts.
We supply `holGerm x f` for total functions (only meaningful if `HolAt f x`),
representatives, substitution of germs, and the `HolRing` structure.
-/

section

noncomputable section

open Topology Filter

namespace OAI.NumberTheory.Transcendence.Analytic
open HolRing

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]

def holFamily (x : X) : HolRing.Family (fun _ => ℂ) x where
  allowed :=
    { carrier := {f | HolAt f x}
      mul_mem' := fun h g => RegAt.mul h g
      add_mem' := fun h g => RegAt.add h g
      algebraMap_mem' := fun _ => regAt_const }
  cont _ h := RegAt.continuousAt h
  op_mem f u h hf := by
    have hu : HolAt (fun y i => u i y) x := regAt_pi.mpr h
    change AnalyticAt ℂ f (fun i => u i x) at hf
    apply ((holAt_of_analyticAt hf).comp hu).congr
    filter_upwards [hu.continuousAt.tendsto.eventually hf.eventually_analyticAt] with _ hy
    exact (op_complex hy).symm

/-- Germs of holomorphic functions at a point of a plot space. -/
def HolOs (x : X) := (holFamily x).Stalk

variable {x : X}

instance instCommRingHolOs : CommRing (HolOs x) := inferInstanceAs (CommRing (holFamily x).Stalk)
instance instAlgebraComplexHolOs : Algebra ℂ (HolOs x) := inferInstanceAs (Algebra ℂ (holFamily x).Stalk)
instance instHolRingHolOs : HolRing (HolOs x) := inferInstanceAs (HolRing (holFamily x).Stalk)

open scoped Classical in
/-- Germ represented by a holomorphic function near `x`. -/
def holGerm (x : X) (f : X → ℂ) : HolOs x :=
  if h : HolAt f x then (holFamily x).germ ⟨f, h⟩ else 0

variable {f g : X → ℂ}

theorem holGerm_of_holAt (h : HolAt f x) :
    holGerm x f = (holFamily x).germ ⟨f, h⟩ := dite_eq_left h

/-- A representative, chosen noncanonically. -/
def HolOs.rep (a : HolOs x) : X → ℂ := ((holFamily x).repr a).1

theorem HolOs.holAt_rep (a : HolOs x) : HolAt a.rep x := ((holFamily x).repr a).2

@[simp]
theorem HolOs.holGerm_rep (a : HolOs x) : holGerm x a.rep = a := by
  rw [holGerm_of_holAt a.holAt_rep]
  exact (holFamily x).germ_repr a

theorem holGerm_eq_iff (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x f = holGerm x g ↔ f =ᶠ[𝓝 x] g := by
  rw [holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact (holFamily x).germ_eq_iff

theorem holGerm_congr (h : f =ᶠ[𝓝 x] g) : holGerm x f = holGerm x g := by
  by_cases hf : HolAt f x
  · exact (holGerm_eq_iff hf (hf.congr h)).mpr h
  · have hg : ¬ HolAt g x := fun hg => hf (hg.congr h.symm)
    simp [holGerm, hf, hg]

theorem value_holGerm (hf : HolAt f x) : value (holGerm x f) = f x := by
  rw [holGerm_of_holAt hf]
  rfl

@[simp]
theorem HolOs.rep_self (a : HolOs x) : a.rep x = value a := by
  simpa using (value_holGerm a.holAt_rep).symm

@[simp]
theorem holGerm_const (c : ℂ) : holGerm x (fun _ => c) = algebraMap ℂ _ c := by
  rw [holGerm_of_holAt regAt_const]
  exact (holFamily x).germ.commutes c

theorem holGerm_add (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y + g y) = holGerm x f + holGerm x g := by
  have h : HolAt (fun y => f y + g y) x := hf.add hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_add (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

theorem holGerm_mul (hf : HolAt f x) (hg : HolAt g x) :
    holGerm x (fun y => f y * g y) = holGerm x f * holGerm x g := by
  have h : HolAt (fun y => f y * g y) x := hf.mul hg
  rw [holGerm_of_holAt h, holGerm_of_holAt hf, holGerm_of_holAt hg]
  exact map_mul (holFamily x).germ ⟨f, hf⟩ ⟨g, hg⟩

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Analytic_Chart
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.holGerm_rep _root_.OAI.NumberTheory.Transcendence.Analytic.HolOs.rep_self _root_.OAI.NumberTheory.Transcendence.Analytic.holGerm_const
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Charts, complex manifolds

Charts are regular open partial homeomorphisms between plot spaces, regular in both directions.
A complex manifold here is a plot space locally admitting holomorphic charts to coordinate
spaces. We allow varying dimension; separation/countability assumptions, if needed, are separate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

/-- Chart of regularity `k`. -/
structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target

/-- Biholomorphic chart. -/
abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y

variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}

namespace RegChart
variable (e : RegChart k X Y)

@[coe, implicit_reducible] def coeFn : X → Y := e.toOpenPartialHomeomorph

instance instCoeFunForall : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩

/-- Inverse chart. -/
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩

@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl

@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl

@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl

@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy

lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz

lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy

@[fun_prop]
lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx

lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy

lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)

/-- Lower regularity. -/
def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩

@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl

section
variable (k X)

/-- Identity chart. -/
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩

@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl

end

section
variable (e' : RegChart k Y Z)

/-- Compose charts. -/
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)

@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _

@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _

@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl

end

section
variable (s : Set X)

/-- Restrict to the interior of a set. -/
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left

@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _

@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _

@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl

end

section
variable (e' : RegChart k Z W)

/-- Product charts. -/
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)

@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl

@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl

end

section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)

/-- View a global homeomorphism as a chart. -/
def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩

@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl

end

end RegChart

section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)

/-- Constructor starting from a partial equivalence. -/
def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg

end

section
variable (s : Set X) (hs : s.Nonempty)

/-- Subtype inclusion is a chart on the interior. -/
def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))

@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl

@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl

@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl

end

/-! ## Building plots and charts using an atlas -/

namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))

/-- Initial structure for an atlas. -/
@[implicit_reducible] def ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)

end Plots

/-! ## Differentials of charts between vector spaces -/

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]

namespace Chart

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)

/-- Chart from a complex linear equivalence. -/
def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)

@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl

end Chart

end

/-! ## Complex manifolds -/

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Immersion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Holomorphic immersions and embeddings

Topological and local analytic predicates on plot spaces. We use split immersions
(split at the level of germs), to have local extension of holomorphic functions.
On manifolds these are the maps with injective differential.
-/

section
noncomputable section

open Filter Topology Function

namespace OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]

structure HolImmersionAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_retract : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id

structure HolIsoAt (f : X → Y) (x : X) : Prop where
  holAt : HolAt f x
  exists_inverse : ∃ g, HolAt g (f x) ∧ g ∘ f =ᶠ[𝓝 x] id ∧ f ∘ g =ᶠ[𝓝 (f x)] id

variable {f f' : X → Y} {g : Y → Z} {x : X} {y : Y} {z : Z}


namespace HolImmersionAt

theorem congr (h : HolImmersionAt f x) (e : f =ᶠ[𝓝 x] f') : HolImmersionAt f' x :=
  ⟨h.holAt.congr e, let ⟨r,hr,he⟩ := h.exists_retract
                    ⟨r,e.self_of_nhds ▸ hr,(e.symm.fun_comp r).trans he⟩⟩

theorem comp (hg : HolImmersionAt g (f x)) (hf : HolImmersionAt f x) :
    HolImmersionAt (g ∘ f) x := by
  obtain ⟨r,hr,er⟩ := hf.exists_retract
  obtain ⟨s,hs,es⟩ := hg.exists_retract
  refine ⟨hg.holAt.comp hf.holAt, r ∘ s, RegAt.comp ?_ hs,
    ((es.comp_tendsto hf.holAt.continuousAt).fun_comp r).trans er⟩
  rwa [show s ((g ∘ f) x) = _ from es.self_of_nhds]

end HolImmersionAt

namespace HolIsoAt

theorem holImmersionAt (h : HolIsoAt f x) : HolImmersionAt f x :=
  ⟨h.holAt, let ⟨_,hr,e,_⟩ := h.exists_inverse; ⟨_,hr,e⟩⟩

theorem map_nhds_eq (h : HolIsoAt f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  have eg : Tendsto g (𝓝 (f x)) (𝓝 x) :=
    hg.continuousAt.tendsto.trans_eq (congrArg nhds e.self_of_nhds)
  refine le_antisymm h.holAt.continuousAt ?_
  simpa only [map_map, map_congr e', map_id] using map_mono (m := f) eg

theorem of_map_nhds (h : HolImmersionAt f x) (hm : 𝓝 (f x) ≤ map f (𝓝 x)) :
    HolIsoAt f x := by
  obtain ⟨g,hg,e⟩ := h.exists_retract
  refine ⟨h.holAt,g,hg,e,?_⟩
  apply Eventually.filter_mono hm
  exact eventually_map.mpr (e.fun_comp f)

theorem congr (h : HolIsoAt f x) (e : f =ᶠ[𝓝 x] f') : HolIsoAt f' x :=
  of_map_nhds (h.holImmersionAt.congr e)
    (by rw [← e.self_of_nhds, ← map_congr e, h.map_nhds_eq])

theorem comp (hg : HolIsoAt g (f x)) (hf : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x :=
  of_map_nhds (hg.holImmersionAt.comp hf.holImmersionAt)
    (by rw [← map_map, hf.map_nhds_eq, hg.map_nhds_eq]; exact le_rfl)

theorem exists_chart_subset {s : Set X} (h : HolIsoAt f x) (hs : s ∈ 𝓝 x) :
    ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f ∧ e.source ⊆ s := by
  obtain ⟨g,hg,e,e'⟩ := h.exists_inverse
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp (inter_mem hs (e.and h.holAt.eventually))
  obtain ⟨V,hV,oV,hy⟩ := mem_nhds_iff.mp (e'.and hg.eventually)
  refine ⟨RegChart.ofPartialEquiv {
    toFun := f
    invFun := g
    source := U ∩ f ⁻¹' V
    target := V ∩ g ⁻¹' U
    map_source' := fun _ h => ⟨h.2, show (g ∘ f) _ ∈ U by rw [(hU h.1).2.1]; exact h.1⟩
    map_target' := fun _ h => ⟨h.2, show (f ∘ g) _ ∈ V by rw [(hV h.1).1]; exact h.1⟩
    left_inv' := fun _ h => (hU h.1).2.1
    right_inv' := fun _ h => (hV h.1).1
  } ?_ ?_ (fun _ h => (hU h.1).2.2) (fun _ h => (hV h.1).2), ⟨hx,hy⟩,rfl,
    fun _ h => (hU h.1).1⟩
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hU h).2.2.continuousAt.continuousWithinAt) oU oV
  · exact ContinuousOn.isOpen_inter_preimage
      (fun _ h => (hV h).2.continuousAt.continuousWithinAt) oV oU

theorem exists_chart (h : HolIsoAt f x) : ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f :=
  let ⟨e,a,b,_⟩ := h.exists_chart_subset univ_mem
  ⟨e,a,b⟩

end HolIsoAt

theorem RegChart.holIsoAt (e : Chart X Y) (hx : x ∈ e.source) : HolIsoAt e x :=
  ⟨e.regAt hx, e.symm, e.symm_regAt (e.map_source hx), e.eventually_left_inv hx,
    e.eventually_right_inv (e.map_source hx)⟩

namespace HolIsoAt

theorem symm {r : Y → X} (h : HolIsoAt f x) (hr : r ∘ f =ᶠ[𝓝 x] id) :
    HolIsoAt r (f x) := by
  obtain ⟨e,hx,rfl⟩ := h.exists_chart
  refine (e.symm.holIsoAt (e.map_source hx)).congr ?_
  rw [← h.map_nhds_eq, EventuallyEq, eventually_map]
  filter_upwards [e.eventually_left_inv hx, hr] with _ a b using a.trans b.symm

theorem exists_symm (h : HolIsoAt f x) :
    ∃ r, HolIsoAt r (f x) ∧ r ∘ f =ᶠ[𝓝 x] id ∧ f ∘ r =ᶠ[𝓝 (f x)] id :=
  let ⟨r,_,l,t⟩ := h.exists_inverse
  ⟨r,h.symm l,l,t⟩

theorem holImmersionAt_comp_iff (h : HolIsoAt f x) :
    HolImmersionAt (g ∘ f) x ↔ HolImmersionAt g (f x) := by
  obtain ⟨r,hr,l,t⟩ := h.exists_symm
  have lr : r (f x) = x := l.self_of_nhds
  refine ⟨fun hg => (HolImmersionAt.comp (g := g ∘ f) ?_ hr.holImmersionAt).congr (t.fun_comp g),
    fun hg => hg.comp h.holImmersionAt⟩
  rwa [lr]

theorem comp_iff (h : HolIsoAt f x) :
    HolIsoAt (g ∘ f) x ↔ HolIsoAt g (f x) :=
  ⟨fun hg => of_map_nhds (h.holImmersionAt_comp_iff.mp hg.holImmersionAt)
    (by rw [← h.map_nhds_eq, map_map, hg.map_nhds_eq]; exact le_rfl),
   fun hg => hg.comp h⟩

end HolIsoAt

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Plots
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instRegAdd _root_.OAI.NumberTheory.Transcendence.Analytic.instRegInv₀Complex _root_.OAI.NumberTheory.Transcendence.Analytic.instRegMul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smooth and holomorphic plots on complex points

The absolute topology on complex points has an enhancement with smooth and
holomorphic plots. Like the topology this is functorial and final for maps
from affine tests `Sp R`. On an affine test one considers all the coordinates
from the ring. It induces plots on each relative complex point space
`π.An s` by the usual subtype instance.

On singular and nonreduced varieties this captures maps **from** manifolds.
Do not expect functions regular on plots to be the correct structure sheaf.
-/

section

noncomputable section

open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S S' : Scheme.{0}} {k : Reg}

namespace Scheme.pt

instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩

end Scheme.pt

namespace Scheme.Hom

@[fun_prop]
theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

@[fun_prop]
theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)

@[fun_prop]
theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : g.pt s = s') (x : π.An s) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x

@[fun_prop]
theorem regAt_an {π' : Y ⟶ S} (w : f ≫ π' = π) (x : π.An s) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.an w) x := f.regAt_anOf _ x

end Scheme.Hom

namespace Sp

variable {R : Type} [CommRing R]

theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl

theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)

variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    RegAt k x t ↔ RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩

theorem regAt_pt_iff {x : T → R →+* ℂ} :
    RegAt k (fun t => Sp.pt (x t)) t ↔ RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]

end Sp

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Polynomial
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.OAI.NumberTheory.Transcendence.Analytic.RegChart.instCoeFunForall _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Plot regularity of polynomial evaluation -/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]

namespace RegAt

@[fun_prop]
theorem mvEval (P : MvPolynomial σ ℂ) {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => P.eval (v x)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact regAt_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hv.apply i)

theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, RegAt k (fun x => v x i) t) :
    RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)

end RegAt

open AlgebraicGeometry

theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : RegAt k (fun x => (f x : R → ℂ)) t) (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)

@[fun_prop]
theorem RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv

end OAI.NumberTheory.Transcendence.Analytic
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Eval
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Analytic.instAlgebraComplexHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instCommRingHolOs _root_.OAI.NumberTheory.Transcendence.Analytic.instHolRingHolOs
attribute [-simp] _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_adj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_global _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.toRingHom_pt_toSpecΓ _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.adj_toSpecΓ _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characterizing the analytic topology via regular functions

* Support to the underlying scheme is continuous.
* Locally-defined regular functions give holomorphic functions on complex points.
* Convergence iff convergence of supports and convergence on regularly defined raws.
* Criteria for continuity and regularity.
* Maps for open immersions are local charts.
* Compatibility with binary products and fiber products.

All of this is absolute and without finiteness hypotheses.
-/

section
noncomputable section

open CategoryTheory Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

namespace Sp

theorem complex_support_mem (x : (Sp R).pt ℂ) (r : R) :
    x.support ∈ PrimeSpectrum.basicOpen r ↔ x.toRingHom r ≠ 0 := by
  rw [← pt_toRingHom x, toRingHom_pt]
  change (¬¬IsUnit (x.toRingHom r)) ↔ _
  simp

theorem continuous_support :
    Continuous (fun x : (Sp R).pt ℂ => x.support) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨r,rfl⟩
  have e : ((fun x : (Sp R).pt ℂ => x.support) ⁻¹' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum _)))
      = {x | x.toRingHom r ≠ 0} := Set.ext fun x => complex_support_mem x r
  erw [e]
  exact isOpen_ne_fun (continuous_toRingHom_apply R r) continuous_const

end Sp

@[fun_prop] theorem Scheme.pt.continuous_support :
    Continuous (fun x : X.pt ℂ => x.support) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact hU.preimage (g.continuous.comp Sp.continuous_support)

namespace Sp

lemma exists_fraction (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, IsUnit (raw s x) ∧ a * raw s x = raw r x := by
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : raw r x = algebraMap R B r := raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s,?_,?_⟩
  · rw [h]
    exact IsLocalization.map_units B s
  · rw [h,h]
    exact e

theorem regAt_eval {x : (Sp R).pt ℂ} {f : (Sp R).Raw}
    (h : (Sp R).RegAt x.support f) :
    RegAt k (fun y => y.eval f) x := by
  obtain ⟨r,s,u,e⟩ := exists_fraction _ (f x.support)
  have hs : x.toRingHom s ≠ 0 := by
    rw [← eval_raw]
    exact (u.map x.evalOs).ne_zero
  have he := (h.mul (regAt_raw s _)).eventuallyEq (regAt_raw r _) e
  apply ((regAt_toRingHom_apply x r).div (regAt_toRingHom_apply x s) hs).congr
  filter_upwards [continuous_support.continuousAt.tendsto.eventually he,
      (continuous_toRingHom_apply R s).continuousAt.eventually_ne hs] with y ey hy
  apply (div_eq_iff hy).mpr
  rw [← eval_raw, ← eval_raw, ← map_mul]
  exact y.eval_congr ey.symm

end Sp

section Final

variable {Z : Type*} [TopologicalSpace Z] {f : X.pt ℂ → Z} {U : Set (X.pt ℂ)}

theorem Scheme.pt.continuousOn_iff (hU : IsOpen U) :
    ContinuousOn f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      ContinuousOn (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h R _ g => h.comp g.continuous_pt.continuousOn (fun _ => id), fun h => ?_⟩
  rw [continuousOn_open_iff hU]
  intro V hV
  apply isOpen_complex_iff.mpr
  intro R _ g
  exact (h R g).isOpen_inter_preimage (hU.preimage g.continuous_pt) hV

variable [Plots Z]

theorem regOn_pt_iff (hU : IsOpen U) :
    RegOn k f U ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      RegOn k (f ∘ g.pt) (g.pt ⁻¹' U) := by
  refine ⟨fun h _ _ g _ hx => (h hx).comp (g.regAt_pt _), fun h => ?_⟩
  have hc := (Scheme.pt.continuousOn_iff hU).mpr
    (fun R _ g => (h R g).continuousOn)
  intro x hx
  filter_upwards [hU.eventually_mem hx] with y hy
  refine ⟨hc.continuousAt (hU.mem_nhds hy), ?_⟩
  rintro l le _ p s rfl ⟨R, _, g, q, e, hq⟩
  rw [e.eq_of_nhds] at hy
  exact (((h R g hy).mono le).comp (Sp.regAt_point_iff.mpr hq)).plotAt.congr (e.symm.fun_comp f)

end Final

local notation "PA" => OAI.NumberTheory.Transcendence.Analytic.RegAt

@[fun_prop] theorem Scheme.pt.regAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    PA k (fun y => y.eval f) x := by
  obtain ⟨U,hx,hU⟩ := h.exists_regOn
  have ho := U.isOpen.preimage continuous_support
  refine (regOn_pt_iff ho).mpr ?_ hx
  intro R _ g
  simp only [Function.comp_def, eval_pt]
  intro y hy
  exact Sp.regAt_eval ((hU _ hy).map g _)

theorem Scheme.RegAt.holAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    HolAt (fun y => y.eval f) x := pt.regAt_eval h

@[fun_prop] theorem Scheme.pt.continuousAt_eval {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ContinuousAt (fun y => y.eval f) x :=
  h.holAt_eval.continuousAt

namespace Scheme.pt

variable {I : Type*} {l : Filter I}

theorem exists_affine (x : X.pt ℂ) :
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (_ : IsOpenImmersion g)
      (y : (Sp R).pt ℂ), g.pt y = x := by
  let f := X.affineCover.f (X.affineCover.idx x.support)
  have h : x.support ∈ Set.range f := X.affineCover.covers _
  have : IsOpenImmersion f := by unfold f; infer_instance
  have e := x.pt_lift f h
  exact ⟨_, _, f, this, _, e⟩

theorem eventually_range_pt (g : X ⟶ Y) [IsOpenImmersion g] (x : X.pt ℂ)
    {v : I → Y.pt ℂ}
    (h : Tendsto (fun i => (v i).support) l (𝓝 (g.pt x).support)) :
    ∀ᶠ i in l, v i ∈ Set.range g.pt := by
  have := g.isOpenEmbedding.isOpen_range.eventually_mem
    (show (g.pt x).support ∈ Set.range g from ⟨_,rfl⟩)
  exact (h.eventually this).mono fun _ => (mem_range_pt_iff _ _).mpr

theorem pull_eval (g : X ⟶ Y) [SurjectiveOnStalks g]
    {x : X.pt ℂ} {f : X.Raw} (h : X.RegAt x.support f) :
    ∃ s : Y.Raw, Y.RegAt (g.pt x).support s ∧
      ∀ᶠ z in 𝓝 x.support, g.rawMap s z = f z := by
  obtain ⟨a,e⟩ := g.stalkMap_surjective x.support (f x.support)
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  exact ⟨s,hs,(hs.map g _).eventuallyEq h e⟩

section Limit

def EvalLimit (u : I → X.pt ℂ) (l : Filter I) (x : X.pt ℂ) : Prop :=
  Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
  ∀ f : X.Raw, X.RegAt x.support f →
    Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f))

variable {u : I → X.pt ℂ} {x : X.pt ℂ}

theorem EvalLimit.of_preimmersion
    (g : X ⟶ Y) [IsPreimmersion g] {v : I → Y.pt ℂ}
    (h : EvalLimit v l (g.pt x)) (e : v =ᶠ[l] g.pt ∘ u) :
    EvalLimit u l x := by
  have hc : Tendsto (fun i => (u i).support) l (𝓝 x.support) :=
    g.isEmbedding.tendsto_nhds_iff.mpr (h.1.congr' (e.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  have ht := h.2 s hs
  rw [eval_pt, x.eval_congr es.self_of_nhds] at ht
  apply ht.congr'
  filter_upwards [e,hc.eventually es] with i ei hi
  rw [ei, Function.comp_apply, eval_pt]
  exact (u i).eval_congr hi

theorem EvalLimit.tendsto_affine {u : I → (Sp R).pt ℂ} {x : (Sp R).pt ℂ}
    (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  rw [(Sp.isEmbedding_toRingHom R).tendsto_nhds_iff,tendsto_pi_nhds]
  intro r
  simpa only [Sp.eval_raw] using! h.2 _ (Sp.regAt_raw r _)

theorem EvalLimit.tendsto (h : EvalLimit u l x) : Tendsto u l (𝓝 x) := by
  classical
  obtain ⟨R,_,g,_,z,rfl⟩ := exists_affine x
  let v : I → (Sp R).pt ℂ := fun i =>
    if h : u i ∈ Set.range g.pt then h.choose else z
  have e : g.pt ∘ v =ᶠ[l] u := by
    filter_upwards [eventually_range_pt g z h.1] with i hi
    simp only [Function.comp_apply,v,OAI.dite_eq_left hi]
    exact hi.choose_spec
  have hv := (EvalLimit.of_preimmersion g h e.symm).tendsto_affine
  exact (g.continuous_pt.continuousAt.tendsto.comp hv).congr' e

theorem tendsto_iff : Tendsto u l (𝓝 x) ↔
    Tendsto (fun i => (u i).support) l (𝓝 x.support) ∧
    ∀ f : X.Raw, X.RegAt x.support f →
      Tendsto (fun i => (u i).eval f) l (𝓝 (x.eval f)) :=
  ⟨fun h => ⟨continuous_support.continuousAt.tendsto.comp h,
    fun _ hf => (continuousAt_eval hf).tendsto.comp h⟩,
   EvalLimit.tendsto⟩

end Limit

section Regular

def EvalReg (k : Reg) (u : T → X.pt ℂ) (t : T) : Prop :=
  ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
    ∀ f : X.Raw, X.RegAt (u z).support f → PA k (fun w => (u w).eval f) z

variable {u : T → X.pt ℂ}

theorem EvalReg.of_preimmersion (g : X ⟶ Y) [IsPreimmersion g]
    {v : T → Y.pt ℂ} (h : EvalReg k v t) (e : v =ᶠ[𝓝 t] g.pt ∘ u) :
    EvalReg k u t := by
  unfold EvalReg
  filter_upwards [h,e.eventuallyEq_nhds] with z hz ez
  have hc : ContinuousAt (fun w => (u w).support) z :=
    g.isEmbedding.continuousAt_iff.mpr (hz.1.congr (ez.fun_comp support))
  refine ⟨hc, fun f hf => ?_⟩
  obtain ⟨s,hs,es⟩ := pull_eval g hf
  apply (hz.2 s (by rw [ez.eq_of_nhds]; exact hs)).congr
  filter_upwards [ez,hc.tendsto.eventually es] with w ew hw
  rw [ew, Function.comp_apply, eval_pt]
  exact (u w).eval_congr hw

theorem EvalReg.affine {u : T → (Sp R).pt ℂ} (h : EvalReg k u t) : PA k u t := by
  rw [Sp.regAt_point_iff, regAt_pi']
  filter_upwards [h] with z hz
  intro r
  simpa only [Sp.eval_raw] using! hz.2 _ (Sp.regAt_raw r _)

theorem EvalReg.regAt (h : EvalReg k u t) : PA k u t := by
  classical
  obtain ⟨R,_,g,_,x,hx⟩ := exists_affine (u t)
  let v : T → (Sp R).pt ℂ := fun z =>
    if h : u z ∈ Set.range g.pt then h.choose else x
  have he : ∀ᶠ z in 𝓝 t, u z ∈ Set.range g.pt :=
    eventually_range_pt g x (by rw [hx]; exact h.self_of_nhds.1)
  have e : g.pt ∘ v =ᶠ[𝓝 t] u := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,v,OAI.dite_eq_left hz]
    exact hz.choose_spec
  have hv := (EvalReg.of_preimmersion g h e.symm).affine
  exact ((g.regAt_pt _).comp hv).congr e

theorem regAt_iff : PA k u t ↔
    ∀ᶠ z in 𝓝 t, ContinuousAt (fun w => (u w).support) z ∧
      ∀ f : X.Raw, X.RegAt (u z).support f → PA k (fun w => (u w).eval f) z :=
  ⟨fun h => h.eventually.mono (fun _ hz =>
      ⟨continuous_support.continuousAt.comp hz.continuousAt,
       fun _ hf => (regAt_eval hf).comp hz⟩),
    EvalReg.regAt⟩

end Regular
end Scheme.pt

namespace Scheme.Hom

variable (f : X ⟶ Y)

theorem range_pt_support [SurjectiveOnStalks f] {K : Type} [Field K] :
    Set.range (f.pt : X.pt K → _) = pt.support ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,hz⟩
    let g := y.evalOs' _ hz.symm
    have hk : RingHom.ker (f.mapOs z) ≤ RingHom.ker g := by
      intro a ha
      apply RingHom.mem_ker.mpr
      by_contra h
      have hu := (isUnit_map_iff g a).mp (isUnit_iff_ne_zero.mpr h)
      exact (hu.map (f.mapOs z)).ne_zero ha
    let h := (f.mapOs z).liftOfSurjective (f.stalkMap_surjective z) ⟨g,hk⟩
    have e : h.comp (f.mapOs z) = g := RingHom.liftOfSurjective_comp ..
    refine ⟨(X.ptOs z).map h, ?_⟩
    rw [pt.pt_map, pt_ptOs, pt.map_map,e]
    exact y.ptOs_map_evalOs' _ _

theorem isEmbedding_pt [IsPreimmersion f] :
    IsEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨isInducing_iff_nhds.mpr (fun x =>
    le_antisymm (map_le_iff_le_comap.mp f.continuous_pt.continuousAt) ?_), f.pt_injective⟩
  have ht : Tendsto (f.pt ∘ id) (comap f.pt (𝓝 (f.pt x))) (𝓝 (f.pt x)) :=
    map_le_iff_le_comap.mpr le_rfl
  exact tendsto_id'.mp (pt.EvalLimit.of_preimmersion f (u := id)
    (pt.tendsto_iff.mp ht) .rfl).tendsto

theorem isOpenEmbedding_pt [IsOpenImmersion f] :
    IsOpenEmbedding (f.pt : X.pt ℂ → _) := by
  refine ⟨f.isEmbedding_pt, ?_⟩
  rw [range_pt_support]
  exact f.isOpenEmbedding.isOpen_range.preimage pt.continuous_support

theorem regAt_pt_comp_iff [IsPreimmersion f] {u : T → X.pt ℂ} :
    PA k (fun z => f.pt (u z)) t ↔ PA k u t :=
  ⟨fun h => (pt.EvalReg.of_preimmersion f (pt.regAt_iff.mp h) .rfl).regAt,
    fun h => (f.regAt_pt _).comp h⟩

variable {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

def anSupport (π : X ⟶ S) (s : S.pt ℂ) : C(π.An s, X) :=
  ⟨fun x => x.1.support, pt.continuous_support.comp continuous_subtype_val⟩

theorem isEmbedding_an [IsPreimmersion f] (w : f ≫ π' = π) :
    IsEmbedding (f.an (s := s) w) :=
  IsEmbedding.of_comp (f.continuous_an w) continuous_subtype_val
    (f.isEmbedding_pt.comp IsEmbedding.subtypeVal)

theorem regAt_an_comp_iff [IsPreimmersion f] (w : f ≫ π' = π) {u : T → π.An s} :
    PA k (fun z => f.an w (u z)) t ↔ PA k u t := by
  rw [regAt_subtype, regAt_subtype]
  exact f.regAt_pt_comp_iff

theorem range_an_support [SurjectiveOnStalks f] (w : f ≫ π' = π) :
    Set.range (f.an (s := s) w) = (π'.anSupport s) ⁻¹' Set.range f := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  · intro hy
    obtain ⟨x,hx⟩ : y.1 ∈ Set.range f.pt := by rw [f.range_pt_support]; exact hy
    exact ⟨⟨x, by rw [← w,pt.pt_comp,hx,y.2]⟩,Subtype.ext hx⟩

theorem isOpenEmbedding_an [IsOpenImmersion f] (w : f ≫ π' = π) :
    IsOpenEmbedding (f.an (s := s) w) :=
  ⟨f.isEmbedding_an w, by
    rw [range_an_support]
    exact f.isOpenEmbedding.isOpen_range.preimage (π'.anSupport s).continuous⟩

def chartOpenAux {U V : Type} [TopologicalSpace U] [Plots U]
    [TopologicalSpace V] [Plots V] [Nonempty U]
    (g : U → V) (h : IsOpenEmbedding g) (hg : ∀ u, HolAt g u)
    (hi : ∀ (v : V → U) (x : V), HolAt (fun z => g (v z)) x → HolAt v x) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.Chart U V where
  toOpenPartialHomeomorph := h.toOpenPartialHomeomorph g
  regOn _ _ := hg _
  regOn_symm := by
    let e := h.toOpenPartialHomeomorph g
    intro x hx
    exact hi _ x (regAt_id.congr
      ((e.open_target.eventually_mem hx).mono fun _ hy => (e.right_inv hy).symm))

def ptOpenChart [IsOpenImmersion f] [Nonempty (X.pt ℂ)] :
    _root_.OAI.NumberTheory.Transcendence.Analytic.Chart (X.pt ℂ) (Y.pt ℂ) :=
  chartOpenAux f.pt f.isOpenEmbedding_pt f.regAt_pt (fun _ _ => f.regAt_pt_comp_iff.mp)

def anOpenChart [IsOpenImmersion f] [Nonempty (π.An s)] (w : f ≫ π' = π) :
    _root_.OAI.NumberTheory.Transcendence.Analytic.Chart (π.An s) (π'.An s) :=
  chartOpenAux (f.an w) (f.isOpenEmbedding_an w) (f.regAt_an w)
    (fun _ _ => (f.regAt_an_comp_iff w).mp)

variable [IsOpenImmersion f]

section

variable [Nonempty (X.pt ℂ)]

@[simp] theorem ptOpenChart_source : f.ptOpenChart.source = Set.univ := rfl

@[simp] theorem ptOpenChart_target : f.ptOpenChart.target = Set.range f.pt :=
  f.isOpenEmbedding_pt.toOpenPartialHomeomorph_target _

@[simp] theorem coe_ptOpenChart : (f.ptOpenChart : X.pt ℂ → Y.pt ℂ) = f.pt := rfl

end

section

variable [Nonempty (π.An s)] (w : f ≫ π' = π)

@[simp] theorem anOpenChart_source :
    (f.anOpenChart (s := s) w).source = Set.univ := rfl

@[simp] theorem anOpenChart_target :
    (f.anOpenChart (s := s) w).target = Set.range (f.an w) :=
  (f.isOpenEmbedding_an w).toOpenPartialHomeomorph_target _

@[simp] theorem coe_anOpenChart :
    (f.anOpenChart w : π.An s → π'.An s) = f.an w := rfl

end

end Scheme.Hom

namespace Scheme.pt
open CategoryTheory.Limits

def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩

lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)

lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))

lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]

lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)

/-- Absolute product on complex points. -/
def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt

end Scheme.pt

open CategoryTheory.Limits

section Pullback

variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

include h

theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e)
    · intro _ u v e
      have e₁ : (v ≫ prod.fst) ≫ f = u := by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e.symm
      have e₂ : (v ≫ prod.snd) ≫ g = u := by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp <;> first | exact prod.lift_fst _ _ | exact prod.lift_snd _ _
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance

open Scheme

theorem _root_.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt

theorem _root_.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩

end Pullback
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Separated
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separated implies separated

And dually, open diagonal implies local injectivity. Also pullbacks as topological pullbacks.
-/

section
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {P X Y S : Scheme.{0}}

section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

/-- Points of a scheme pullback as the topological pullback. -/
def _root_.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)

theorem _root_.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl

end Pullback

namespace Scheme.Hom

variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, IsPullback.ptHomeomorph_val, ← pt.pt_comp,
    pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl

section

variable [IsOpenImmersion (pullback.diagonal f)]

theorem isLocallyInjective_pt : IsLocallyInjective (f.pt : X.pt ℂ → _) := by
  rw [IsLocallyInjective_iff_isOpenEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isOpenEmbedding _).comp (isOpenEmbedding_pt _)

end

end Scheme.Hom
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Smooth_RingDefs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local coordinates, ring definitions

AG foundation. Parameters in the smooth sense (not necessarily vanishing).
The coordinates need not be global coordinates: the map to affine space
is required to be formally smooth (formally étale for a full chart).
-/

section
noncomputable section

open scoped TensorProduct
open scoped KaehlerDifferential

namespace RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

/-- A (partial) smooth coordinate system for `f`. -/
def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth

/-- A full étale coordinate system for `f`. -/
def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale

end RingHom
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Smooth_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs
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

/-- Locally of finite presentation at a point. -/
def FPAt (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ LocallyOfFinitePresentation (U.ι ≫ f)

/-- Smooth at a point. -/
structure SmoothAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallySmooth

/-- Étale at a point. -/
structure EtaleAt (f : X ⟶ S) (x : X) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormallyEtale

/-- Smoothness with a (possibly partial) relative coordinate system. -/
structure Coord (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalCoord z

/-- Smoothness with a full relative coordinate system. -/
structure Chart (f : X ⟶ S) (x : X) (z : ι → X.Os x) : Prop where
  fpAt : f.FPAt x
  formal : (f.mapOs x).FormalChart z

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Smooth_RingBasic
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

lemma formallyEtale_iff :
    f.FormallyEtale ↔ f.FormallySmooth ∧ f.FormallyUnramified := by
  let := f.toAlgebra
  exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.trans and_comm

lemma FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth :=
  (formallyEtale_iff.mp hf).1

lemma FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified :=
  (formallyEtale_iff.mp hf).2

lemma FormallyEtale.of_bijective (hf : Bijective f) : f.FormallyEtale :=
  formallyEtale_iff.mpr ⟨.of_bijective hf, .of_surjective hf.2⟩

lemma FormallyEtale.localization [Algebra R A] (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).FormallyEtale :=
  formallyEtale_algebraMap.mpr (.of_isLocalization M)

lemma FormallySmooth.of_comp (hf : f.FormallyUnramified)
    (h : (g.comp f).FormallySmooth) : g.FormallySmooth := by
  algebraize [f, g, g.comp f]
  exact Algebra.FormallySmooth.of_restrictScalars R A B

lemma FormallySmooth.lift (hf : f.FormallySmooth)
    {p : B →+* C} (surj : Surjective p) (nilp : IsNilpotent (ker p))
    {r : R →+* B} {a : A →+* C} (h : p.comp r = a.comp f) :
    ∃ b : A →+* B, p.comp b = a ∧ b.comp f = r := by
  algebraize [f, r, p.comp r]
  let q : B →ₐ[R] C := ⟨p, fun _ ↦ rfl⟩
  let x : A →ₐ[R] C := ⟨a, RingHom.congr_fun h.symm⟩
  let y := Algebra.FormallySmooth.liftOfSurjective x q surj nilp
  exact ⟨y.toRingHom, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
    x q surj nilp), RingHom.ext y.commutes⟩

lemma FormallyUnramified.ext (hf : f.FormallyUnramified) {p : B →+* C}
    (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f) : a = b := by
  algebraize [f, b.comp f]
  let x : A →ₐ[R] B := ⟨a, RingHom.congr_fun hh⟩
  let y : A →ₐ[R] B := ⟨b, fun _ ↦ rfl⟩
  exact congrArg AlgHom.toRingHom
    (Algebra.FormallyUnramified.lift_unique_of_ringHom p nilp x y h)

-- Self-thickening tests via the same universal square-zero extensions as Mathlib's
-- Algebra.FormallySmooth.of_comp_surjective,
-- Algebra.FormallyUnramified.iff_comp_injective_of_small.

lemma FormallySmooth.of_lift (h : ∀ ⦃D : Type max u v⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r) :
    f.FormallySmooth := by
  let := f.toAlgebra
  let P := Algebra.Generators.self R A
  let a := IsScalarTower.toAlgHom R P.Ring A
  let p := a.kerSquareLift
  have surj : Surjective p :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ P.algebraMap_surjective
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨b, h1, h2⟩ := h p.toRingHom surj sq _ p.comp_algebraMap
  exact Algebra.FormallySmooth.of_split a ⟨b, RingHom.congr_fun h2⟩
    (AlgHom.ext (RingHom.congr_fun h1))

lemma FormallyUnramified.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f → a = b) :
    f.FormallyUnramified := by
  let := f.toAlgebra
  let p := (Algebra.TensorProduct.lmul' R (S := A)).kerSquareLift
  have sq : ker p.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  constructor
  by_contra! hn
  obtain ⟨a, b, ne⟩ := (KaehlerDifferential.endEquiv R A).injective.nontrivial
  exact ne (Subtype.ext (AlgHom.coe_ringHom_injective (h p.toRingHom sq _ _
    (congrArg AlgHom.toRingHom a.2) (congrArg AlgHom.toRingHom b.2)
    (a.1.comp_algebraMap.trans b.1.comp_algebraMap.symm))))

variable {ι : Type w} {κ : Type*} {z : ι → A} {t : κ → B}
open MvPolynomial

/-- Coordinates distinguishing infinitesimally close points. -/
def UnramCoord (f : R →+* A) (z : ι → A) : Prop :=
  (eval₂Hom f z).FormallyUnramified

lemma formalChart_iff : f.FormalChart z ↔ f.FormalCoord z ∧ f.UnramCoord z :=
  formallyEtale_iff

lemma FormalCoord.formallySmooth (h : f.FormalCoord z) : f.FormallySmooth := by
  have : (eval₂Hom f z).comp (algebraMap R _) = f := RingHom.ext (eval₂Hom_C _ _)
  rw [← this]
  exact .comp (formallySmooth_algebraMap.mpr inferInstance) h

lemma UnramCoord.ext (hf : f.UnramCoord z)
    {p : B →+* C} (nilp : IsNilpotent (ker p)) {a b : A →+* B}
    (h : p.comp a = p.comp b) (hh : a.comp f = b.comp f)
    (hz : ∀ i, a (z i) = b (z i)) : a = b :=
  FormallyUnramified.ext hf nilp h (by rw [comp_eval₂Hom, comp_eval₂Hom, hh, funext hz])

lemma FormalCoord.of_lift (h : ∀ ⦃D : Type max u v w⦄ [CommRing D] (p : D →+* A),
    Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  refine FormallySmooth.of_lift fun D _ p surj sq r hr ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq (r.comp MvPolynomial.C)
    (by rw [← RingHom.comp_assoc, hr]; exact RingHom.ext (eval₂Hom_C _ _))
    (fun i ↦ r (X i)) (fun i ↦ by simpa using RingHom.congr_fun hr (X i))
  refine ⟨b, hp, ringHom_ext (fun x ↦ ?_) (fun i ↦ ?_)⟩
  · rw [RingHom.comp_apply, eval₂Hom_C]
    exact RingHom.congr_fun hb x
  · simpa using hz i

lemma UnramCoord.of_ext (h : ∀ ⦃D : Type v⦄ [CommRing D] (p : D →+* A),
    ker p ^ 2 = ⊥ → ∀ (a b : A →+* D), p.comp a = RingHom.id _ →
    p.comp b = RingHom.id _ → a.comp f = b.comp f →
    (∀ i, a (z i) = b (z i)) → a = b) :
    f.UnramCoord z :=
  FormallyUnramified.of_ext fun _ _ p sq a b ha hb hab ↦ h p sq a b ha hb
    (RingHom.ext fun x ↦ by simpa using RingHom.congr_fun hab (MvPolynomial.C x))
    (fun i ↦ by simpa using RingHom.congr_fun hab (X i))

lemma formalCoord_empty [IsEmpty ι] : f.FormalCoord z ↔ f.FormallySmooth := by
  refine ⟨FormalCoord.formallySmooth, fun h ↦ FormalCoord.of_lift fun D _ p surj sq r hr v hv ↦ ?_⟩
  obtain ⟨b, hp, hb⟩ := h.lift surj ⟨2, sq⟩ (a := RingHom.id _) hr
  exact ⟨b, hp, hb, isEmptyElim⟩

lemma FormallyUnramified.unramCoord (h : f.FormallyUnramified) (z : ι → A) : f.UnramCoord z :=
  UnramCoord.of_ext fun _ _ _ sq _ _ ha hb hab _ ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab

lemma unramCoord_empty [IsEmpty ι] : f.UnramCoord z ↔ f.FormallyUnramified :=
  ⟨fun h ↦ .of_ext fun _ _ _ sq _ _ ha hb hab ↦ h.ext ⟨2, sq⟩ (ha.trans hb.symm) hab isEmptyElim,
   fun h ↦ h.unramCoord _⟩

lemma formalChart_empty [IsEmpty ι] : f.FormalChart z ↔ f.FormallyEtale := by
  rw [formalChart_iff, formallyEtale_iff, formalCoord_empty, unramCoord_empty]

lemma FormalCoord.postcomp (hf : f.FormalCoord z) (hg : g.FormallySmooth) :
    (g.comp f).FormalCoord (g ∘ z) := by
  unfold FormalCoord
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallySmooth
  rw [← comp_eval₂Hom]
  exact .comp hf hg

lemma FormalChart.postcomp (hf : f.FormalChart z) (hg : g.FormallyEtale) :
    (g.comp f).FormalChart (g ∘ z) := by
  unfold FormalChart
  change (eval₂Hom (g.comp f) (fun i ↦ g (z i))).FormallyEtale
  rw [← comp_eval₂Hom]
  exact .comp hf hg

end RingHom
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs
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

lemma locallyOfFinitePresentation_of_comp_ft (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyOfFinitePresentation (f ≫ g)] [LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  refine (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
    ((RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left)).mpr fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show g (f x) ∈ (⊤ : Z.Opens) from trivial)
  obtain ⟨V, hV, hxV, leV⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ g ⁻¹ᵁ U from hxU)
  obtain ⟨W, hW, hxW, leW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hxW, leW,
    RingHom.FinitePresentation.of_comp_finiteType _ ?_ (g.finiteType_appLE hU hV leV)⟩
  rw [← CommRingCat.hom_comp]
  erw [f.appLE_comp_appLE]
  exact (f ≫ g).finitePresentation_appLE hU hW _

namespace Scheme.Hom

variable {x : X}

lemma fpAt (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) : f.FPAt x :=
  ⟨⊤, trivial, inferInstance⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma fp_iff_forall_fpAt : LocallyOfFinitePresentation f ↔ ∀ x, f.FPAt x := by
  refine ⟨fun _ ↦ fpAt f, fun h ↦ ?_⟩
  choose U hx hU using h
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @LocallyOfFinitePresentation) U
    (top_le_iff.mp ?_) hU
  exact fun x _ ↦ le_iSup U x (hx x)

lemma FPAt.shrink (h : f.FPAt x) {U : X.Opens} (hx : x ∈ U) :
    ∃ V ≤ U, x ∈ V ∧ LocallyOfFinitePresentation (V.ι ≫ f) := by
  obtain ⟨V, hxV, hV⟩ := h
  refine ⟨U ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
  rw [← X.homOfLE_ι (inf_le_right (a := U) (b := V)), Category.assoc]
  infer_instance

lemma FPAt.comp (hf : f.FPAt x) (hg : g.FPAt (f x)) : (f ≫ g).FPAt x := by
  obtain ⟨U, hx, hU⟩ := hg
  obtain ⟨V, leV, hxV, hV⟩ := hf.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  have : LocallyOfFinitePresentation (f.resLE U V leV ≫ U.ι) := by rwa [f.resLE_comp_ι]
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) U.ι
  refine ⟨V, hxV, ?_⟩
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc]
  infer_instance

lemma FPAt.of_comp_ft (h : (f ≫ g).FPAt x) {U : Y.Opens} (hx : f x ∈ U)
    [LocallyOfFiniteType (U.ι ≫ g)] : f.FPAt x := by
  obtain ⟨V, leV, hxV, hV⟩ := h.shrink (show x ∈ f ⁻¹ᵁ U from hx)
  rw [← Category.assoc, ← f.resLE_comp_ι leV, Category.assoc] at hV
  have := locallyOfFinitePresentation_of_comp_ft (f.resLE U V leV) (U.ι ≫ g)
  refine ⟨V, hxV, ?_⟩
  rw [← f.resLE_comp_ι leV]
  infer_instance

lemma FPAt.of_comp (h : (f ≫ g).FPAt x) (hg : g.FPAt (f x)) : f.FPAt x :=
  let ⟨_U, hx, _hU⟩ := hg
  h.of_comp_ft hx

lemma FPAt.of_open (h : (f ≫ g).FPAt x) [IsOpenImmersion f] : g.FPAt (f x) := by
  obtain ⟨U, hx, hU⟩ := h
  rw [← Category.assoc] at hU
  refine ⟨(U.ι ≫ f).opensRange, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rw [← isoOpensRange_inv_comp, Category.assoc]
  infer_instance

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}


lemma smoothAt (f : X ⟶ Y) [Smooth f] (x : X) : f.SmoothAt x :=
  ⟨f.fpAt x, mem_smoothLocus.mp ((f.smoothLocus_eq_top).ge (show x ∈ (⊤ : X.Opens) from trivial))⟩

lemma etaleAt (f : X ⟶ Y) [AlgebraicGeometry.Etale f] (x : X) : f.EtaleAt x :=
  ⟨f.fpAt x, RingHom.formallyEtale_iff.mpr
    ⟨(f.smoothAt x).formal, FormallyUnramified.stalkMap _ _⟩⟩

lemma EtaleAt.smoothAt (h : f.EtaleAt x) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩

lemma smooth_iff_forall_smoothAt : Smooth f ↔ ∀ x, f.SmoothAt x := by
  refine ⟨fun _ ↦ f.smoothAt, fun h ↦ ?_⟩
  have := fp_iff_forall_fpAt.mpr (fun x ↦ (h x).fpAt)
  exact smoothLocus_eq_top_iff.mp (top_le_iff.mp fun x _ ↦ mem_smoothLocus.mpr (h x).formal)

variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Coord.smoothAt (h : f.Coord x z) : f.SmoothAt x :=
  ⟨h.fpAt, h.formal.formallySmooth⟩

lemma coord_empty [IsEmpty ι] : f.Coord x z ↔ f.SmoothAt x :=
  ⟨Coord.smoothAt, fun h ↦ ⟨h.fpAt, RingHom.formalCoord_empty.mpr h.formal⟩⟩

lemma chart_empty [IsEmpty ι] : f.Chart x z ↔ f.EtaleAt x :=
  ⟨fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mp h.formal⟩,
   fun h ↦ ⟨h.fpAt, RingHom.formalChart_empty.mpr h.formal⟩⟩

lemma SmoothAt.comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).SmoothAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma SmoothAt.of_comp (h : (f ≫ g).SmoothAt x) (hg : g.EtaleAt (f x)) :
    f.SmoothAt x :=
  ⟨h.fpAt.of_comp hg.fpAt,
    .of_comp hg.formal.formallyUnramified (by rw [← comp_mapOs]; exact h.formal)⟩

lemma EtaleAt.comp (hf : f.EtaleAt x) (hg : g.EtaleAt (f x)) :
    (f ≫ g).EtaleAt x :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

section

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  {a : R →+* A} {b : A →+* B} {w : ι → A}

lemma _root_.RingHom.FormalCoord.of_postcomp_bijective
    (h : (b.comp a).FormalCoord (b ∘ w)) (hb : Function.Bijective b) : a.FormalCoord w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)

lemma _root_.RingHom.FormalChart.of_postcomp_bijective
    (h : (b.comp a).FormalChart (b ∘ w)) (hb : Function.Bijective b) : a.FormalChart w := by
  let e := RingEquiv.ofBijective b hb
  simpa only [Function.comp_def, show ∀ x, e.symm.toRingHom (b x) = x from e.symm_apply_apply,
    show e.symm.toRingHom.comp (b.comp a) = a from RingHom.ext fun _ ↦ e.symm_apply_apply _]
    using h.postcomp (g := e.symm.toRingHom) (.of_bijective e.symm.bijective)

end

lemma bijective_stalk_open (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

lemma Coord.of_open (h : (f ≫ g).Coord x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Coord (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩

lemma SmoothAt.of_open (h : (f ≫ g).SmoothAt x) [IsOpenImmersion f] :
    g.SmoothAt (f x) :=
  (coord_empty (z := Empty.elim)).mp (Coord.of_open (coord_empty.mpr h))

lemma Chart.of_open (h : (f ≫ g).Chart x (f.mapOs x ∘ t)) [IsOpenImmersion f] :
    g.Chart (f x) t := by
  have hr := h.formal
  rw [comp_mapOs] at hr
  exact ⟨h.fpAt.of_open, hr.of_postcomp_bijective (bijective_stalk_open ..)⟩

lemma EtaleAt.of_open (h : (f ≫ g).EtaleAt x) [IsOpenImmersion f] :
    g.EtaleAt (f x) :=
  (chart_empty (z := Empty.elim)).mp (Chart.of_open (chart_empty.mpr h))

lemma SmoothAt.eventually (h : f.SmoothAt x) : ∀ᶠ y in 𝓝 x, f.SmoothAt y := by
  obtain ⟨U, hx, hU⟩ := h.fpAt
  let a : U := ⟨x, hx⟩
  have ha : a ∈ (U.ι ≫ f).smoothLocus :=
    mem_smoothLocus.mpr (((U.ι.smoothAt a).comp h).formal)
  have hop := U.ι.isOpenEmbedding.isOpenMap _ (U.ι ≫ f).smoothLocus.isOpen
  apply mem_of_superset (hop.mem_nhds (show x ∈ _ from ⟨a, ha, rfl⟩))
  rintro _ ⟨y, hy, rfl⟩
  exact SmoothAt.of_open ⟨Hom.fpAt _ _, mem_smoothLocus.mp hy⟩

lemma SmoothAt.nhds (h : f.SmoothAt x) : ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, smooth_iff_forall_smoothAt.mpr fun y ↦
    (smoothAt _ y).comp (hU y.property)⟩

section affine

variable {U : Y.Opens} {V : X.Opens}

lemma _root_.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs
    (hV : IsAffineOpen V) (hx : x ∈ V) : (X.germOs V x hx).FormallyEtale := by
  let := (X.germOs V x hx).toAlgebra
  have : IsLocalization.AtPrime (X.Os x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  exact RingHom.FormallyEtale.localization (R := Γ(X, V)) (A := X.Os x)
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl

lemma comp_germOs_appLE (f : X ⟶ Y) (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    (f.mapOs x).comp (Y.germOs U (f x) (e hx)) =
      (X.germOs V x hx).comp (f.appLE U V e).hom :=
  RingHom.ext fun a ↦ (f.mapOs_germOs _ _ _ _).trans
    (X.germOs_res (CategoryTheory.homOfLE e) x hx (f.app U a)).symm

lemma exists_affine_pair_nhds (f : X ⟶ Y) (x : X) :
    ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧
      V ≤ f ⁻¹ᵁ U ∧ x ∈ V := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨U, V, hU, hV, e, hxV⟩

lemma formallyUnramified_mapOs_iff (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V e).hom.toAlgebra
    (f.mapOs x).FormallyUnramified ↔
      hV.primeIdealOf ⟨x, hx⟩ ∈ Algebra.unramifiedLocus Γ(Y, U) Γ(X, V) := by
  let := (f.appLE U V e).hom.toAlgebra
  let := (X.germOs V x hx).toAlgebra
  let := ((X.germOs V x hx).comp (f.appLE U V e).hom).toAlgebra
  let p := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsLocalization.AtPrime (X.Os x) p := hV.isLocalization_stalk ⟨x, hx⟩
  have : IsScalarTower Γ(Y, U) Γ(X, V) (X.Os x) := .of_algebraMap_eq' rfl
  refine Iff.trans (b := ((f.mapOs x).comp (Y.germOs U (f x) (e hx))).FormallyUnramified)
    ⟨(hU.formallyEtale_germOs _).formallyUnramified.comp, .of_comp⟩ ?_
  rw [comp_germOs_appLE f e hx]
  exact Algebra.FormallyUnramified.iff_of_equiv ((IsLocalization.algEquiv
    p.primeCompl (X.Os x) (Localization.AtPrime p)).restrictScalars Γ(Y, U))

lemma formallyUnramified_iff_forall_mapOs :
    FormallyUnramified f ↔ ∀ x, (f.mapOs x).FormallyUnramified := by
  refine ⟨fun _ x ↦ FormallyUnramified.stalkMap _ _, fun h ↦
    ⟨fun {U} hU {V} hV e ↦ ?_⟩⟩
  let := (f.appLE U V e).hom.toAlgebra
  refine Algebra.formallyUnramified_iff_forall.mpr fun q ↦ ?_
  have hs : Function.Surjective hV.primeIdealOf := fun q ↦
    ⟨hV.isoSpec.inv q, congrArg (fun (g : Spec Γ(X,V) ⟶ Spec Γ(X,V)) ↦ g q) hV.isoSpec.inv_hom_id⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs q
  exact (formallyUnramified_mapOs_iff hU hV e hx).mp (h x)

lemma eventually_formallyUnramified_mapOs [LocallyOfFiniteType f]
    (h : (f.mapOs x).FormallyUnramified) :
    ∀ᶠ y in 𝓝 x, (f.mapOs y).FormallyUnramified := by
  obtain ⟨U, V, hU, hV, e, hx⟩ := f.exists_affine_pair_nhds x
  let := (f.appLE U V e).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  have op : IsOpen (hV.primeIdealOf ⁻¹' Algebra.unramifiedLocus Γ(Y, U) Γ(X, V)) :=
    Algebra.isOpen_unramifiedLocus.preimage hV.isoSpec.hom.continuous
  apply mem_of_superset ((V.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds
    ⟨⟨x, hx⟩, (formallyUnramified_mapOs_iff hU hV e hx).mp h, rfl⟩)
  rintro _ ⟨⟨y, hy⟩, h', rfl⟩
  exact (formallyUnramified_mapOs_iff hU hV e hy).mpr h'

end affine

lemma etaleAt_iff :
    f.EtaleAt x ↔ f.SmoothAt x ∧ (f.mapOs x).FormallyUnramified :=
  ⟨fun h ↦ ⟨h.smoothAt, h.formal.formallyUnramified⟩,
    fun ⟨s, u⟩ ↦ ⟨s.fpAt, RingHom.formallyEtale_iff.mpr ⟨s.formal, u⟩⟩⟩

lemma etale_iff_forall_etaleAt : AlgebraicGeometry.Etale f ↔ ∀ x, f.EtaleAt x := by
  refine ⟨fun _ ↦ f.etaleAt, fun h ↦ ?_⟩
  have := smooth_iff_forall_smoothAt.mpr (fun x ↦ (h x).smoothAt)
  have := formallyUnramified_iff_forall_mapOs.mpr (fun x ↦ (h x).formal.formallyUnramified)
  exact AlgebraicGeometry.Etale.of_formallyUnramified_of_flat _

set_option backward.isDefEq.respectTransparency.types false in
lemma EtaleAt.eventually (h : f.EtaleAt x) : ∀ᶠ y in 𝓝 x, f.EtaleAt y := by
  obtain ⟨U, hx, hU⟩ := h.smoothAt.nhds
  have atU := ((U.ι.etaleAt ⟨x, hx⟩).comp h).formal.formallyUnramified
  obtain ⟨V, hV, op, hxV⟩ := mem_nhds_iff.mp (eventually_formallyUnramified_mapOs atU)
  apply mem_of_superset ((U.ι.isOpenEmbedding.isOpenMap _ op).mem_nhds ⟨⟨x, hx⟩, hxV, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  exact EtaleAt.of_open (etaleAt_iff.mpr ⟨Hom.smoothAt _ y, hV hy⟩)

lemma EtaleAt.nhds (h : f.EtaleAt x) :
    ∃ U : X.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp h.eventually
  exact ⟨⟨U, op⟩, hx, etale_iff_forall_etaleAt.mpr fun y ↦
    (etaleAt _ y).comp (hU y.property)⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_SmoothLift
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smooth lifting over henselian local rings for scheme points
-/

section
noncomputable section

open CategoryTheory Filter Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

theorem SmoothAt.exists_affine_pair {x : X} (h : f.SmoothAt x) :
    ∃ (R S : Type u) (_ : CommRing R) (_ : CommRing S)
      (i : Sp R ⟶ Y) (_ : IsOpenImmersion i)
      (j : Sp S ⟶ X) (_ : IsOpenImmersion j)
      (g : R →+* S),
      x ∈ Set.range j ∧ Sp.map g ≫ i = j ≫ f ∧ g.Smooth := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨W,hW,oW,hxW⟩ := mem_nhds_iff.mp h.eventually
  obtain ⟨V,hV,hxV,hVW⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U ⊓ (⟨W,oW⟩ : X.Opens) from ⟨hxU,hxW⟩)
  have e := hU.SpecMap_appLE_fromSpec f hV (hVW.trans inf_le_left)
  refine ⟨Γ(Y,U), Γ(X,V), inferInstance, inferInstance, hU.fromSpec,inferInstance,
    hV.fromSpec,inferInstance,(f.appLE U V (hVW.trans inf_le_left)).hom,
    hV.range_fromSpec.ge hxV,e, (HasRingHomProperty.Spec_iff (P := @Smooth)).mp ?_⟩
  rw [smooth_iff_forall_smoothAt]
  intro z
  refine .of_comp ?_ (etaleAt hU.fromSpec _)
  rw [e]
  exact (smoothAt hV.fromSpec z).comp (hW (hVW (hV.range_fromSpec.le ⟨z,rfl⟩)).2)

end AlgebraicGeometry.Scheme.Hom

open IsLocalRing in
theorem RingHom.Smooth.exists_lift_henselian {R S A k : Type*}
    [CommRing R] [CommRing S] [CommRing A] [HenselianLocalRing A] [Field k]
    {f : R →+* S} (h : f.Smooth)
    {p : A →+* k} [IsLocalHom p] (hp : Function.Surjective p)
    {x : S →+* k} {y : R →+* A} (he : x.comp f = p.comp y) :
    ∃ z : S →+* A, p.comp z = x ∧ z.comp f = y := by
  let := f.toAlgebra
  let := y.toAlgebra
  have : Algebra.Smooth R S := h
  have hpres (a : A) : ResidueField.lift p (residue A a) = p a := rfl
  let e := RingEquiv.ofBijective (ResidueField.lift p)
    ⟨(ResidueField.lift p).injective, fun z => by
      obtain ⟨a,rfl⟩ := hp z; exact ⟨_,hpres a⟩⟩
  have hc (r : R) : e (algebraMap R (ResidueField A) r) = x (f r) :=
    DFunLike.congr_fun he.symm r
  obtain ⟨g,hg⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_lift (A := R)
    (.mk (e.symm.toRingHom.comp x) (fun r => e.symm_apply_eq.mpr (hc r).symm))
  exact ⟨g.toRingHom, RingHom.ext fun s =>
    (e.eq_symm_apply.mp (hg s)), g.comp_algebraMap⟩
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_An_Etale
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
attribute [-simp] _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.evalΓ_adj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_global _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.toRingHom_pt_toSpecΓ _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.adj_toSpecΓ _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Étale maps are analytic-local isomorphisms

First we lift a solution over holomorphic germs by henselianity, then spread by
finite presentation to get an actual local section. Local injectivity via diagonal.
-/

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence.Analytic CategoryTheory

namespace AlgebraicGeometry

namespace Sp

variable {R S : Type} [CommRing R] [CommRing S]
  {T : Type} [TopologicalSpace T] [Plots T] {t : T}

def holGermHom {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t) :
    R →+* HolOs t where
  toFun a := holGerm t fun z => u z a
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; exact holGerm_add (hu.apply a) (hu.apply b)
  map_mul' a b := by simp only [map_mul]; exact holGerm_mul (hu.apply a) (hu.apply b)

theorem factor {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    (f : R →+* S) (hf : Function.Surjective f) (hfg : (RingHom.ker f).FG)
    (v : S →+* HolOs t) (he : holGermHom hu = v.comp f) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = HolRing.value.toRingHom.comp v ∧
      ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  obtain ⟨s,hs⟩ := hfg
  have hz : ∀ᶠ z in 𝓝 t, ∀ r ∈ s, u z r = 0 := by
    refine (eventually_all_finset _).mpr fun r hr => ?_
    have hr0 : f r = 0 := RingHom.mem_ker.mp (hs.le <| Submodule.subset_span hr)
    apply (holGerm_eq_iff (hu.apply r) regAt_const).mp
    change holGermHom hu r = _
    rw [he, RingHom.comp_apply, hr0, holGerm_const, map_zero, map_zero]
  classical
  let w := fun z => if h : RingHom.ker f ≤ RingHom.ker (u z) then
      f.liftOfSurjective hf ⟨u z,h⟩ else HolRing.value.toRingHom.comp v
  have hw : ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
    filter_upwards [hz] with z hz'
    have h : RingHom.ker f ≤ RingHom.ker (u z) := by rw [← hs]; exact Ideal.span_le.mpr hz'
    simp only [w, OAI.dite_eq_left h, RingHom.liftOfSurjective_comp]
  refine ⟨w, ?_, ?_, hw⟩
  · rw [regAt_pi']
    filter_upwards [eventually_eventually_nhds.mpr hw, hu.eventually] with z h hz b
    obtain ⟨r,rfl⟩ := hf b
    exact (hz.apply r).congr (h.mono fun _ e => DFunLike.congr_fun e.symm r)
  · apply (RingHom.cancel_right hf).mp
    rw [hw.self_of_nhds, RingHom.comp_assoc, ← he]
    exact RingHom.ext fun r => (value_holGerm (hu.apply r)).symm

open MvPolynomial in
theorem exists_lift {u : T → R →+* ℂ} (hu : HolAt (fun z => (u z : R → ℂ)) t)
    {f : R →+* S} (hf : f.Smooth) {x : S →+* ℂ} (hx : x.comp f = u t) :
    ∃ w : T → S →+* ℂ, HolAt (fun z => (w z : S → ℂ)) t ∧
      w t = x ∧ ∀ᶠ z in 𝓝 t, (w z).comp f = u z := by
  have := HolRing.henselianLocalRing (HolOs t)
  have surj : Function.Surjective (HolRing.value (A := HolOs t)).toRingHom :=
    fun c => ⟨algebraMap ℂ _ c, HolRing.value.commutes c⟩
  have : IsLocalHom (HolRing.value (A := HolOs t)).toRingHom :=
    ⟨fun _ hx => HolRing.isUnit_iff.mpr hx.ne_zero⟩
  obtain ⟨v,rfl,hv⟩ := hf.exists_lift_henselian surj (y := holGermHom hu)
    (hx.trans (RingHom.ext fun r => (value_holGerm (hu.apply r)).symm))
  let := f.toAlgebra
  have : Algebra.Smooth R S := hf
  obtain ⟨n,P,hP,hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let y := fun z => eval₂Hom (u z) (fun i => (v (P (X i))).rep z)
  have hy : HolAt (fun z => (y z : _ → ℂ)) t := Sp.regAt_pt_iff.mp
    (regAt_pt_mvEval₂Hom hu (RegAt.pi fun _ => HolOs.holAt_rep _))
  have yc (z) : (y z).comp C = u z := eval₂Hom_comp_C ..
  have Pc : P.toRingHom.comp C = f := P.comp_algebraMap
  have he : holGermHom hy = v.comp P.toRingHom := by
    refine ringHom_ext' ?_ fun i => ?_
    · rw [RingHom.comp_assoc, Pc, hv]
      exact RingHom.ext fun r => holGerm_congr (.of_forall fun z => DFunLike.congr_fun (yc z) r)
    · change holGerm t (fun z => y z (X i)) = v (P (X i))
      simp [y]
  obtain ⟨w,hw,hw0,e⟩ := factor hy P.toRingHom hP hfg v he
  exact ⟨w,hw,hw0, e.mono fun z h => by rw [← Pc, ← RingHom.comp_assoc, h, yc]⟩

theorem lift_pt {f : R →+* S} (hf : f.Smooth)
    {u : T → (Sp R).pt ℂ} (hu : HolAt u t)
    {x : (Sp S).pt ℂ} (hx : (Sp.map f).pt x = u t) :
    ∃ w, HolAt w t ∧ w t = x ∧ (Sp.map f).pt ∘ w =ᶠ[𝓝 t] u := by
  have h : x.toRingHom.comp f = (u t).toRingHom := by rw [← hx, Sp.map_pt, Sp.toRingHom_pt]
  obtain ⟨w,hw,hw0,e⟩ := exists_lift (Sp.regAt_point_iff.mp hu) hf h
  refine ⟨fun z => Sp.pt (w z), Sp.regAt_pt_iff.mpr hw,
    by simp only [hw0,Sp.pt_toRingHom], e.mono fun z he => ?_⟩
  rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, he, Sp.pt_toRingHom]

end Sp

namespace Scheme.Hom

variable {X Y : Scheme.{0}} {f : X ⟶ Y}

section
variable {x : X.pt ℂ}

theorem holIsoAt_pt_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X.pt ℂ) :
    HolIsoAt f.pt x :=
  letI := Nonempty.intro x
  f.ptOpenChart.holIsoAt (by simp)


theorem SmoothAt.exists_ptSection (h : f.SmoothAt x.support) :
    ∃ g : Y.pt ℂ → X.pt ℂ, HolAt g (f.pt x) ∧ g (f.pt x) = x ∧
      f.pt ∘ g =ᶠ[𝓝 (f.pt x)] id := by
  obtain ⟨R,S,_,_,i,_,j,_,p,hx,e,hp⟩ := h.exists_affine_pair
  obtain ⟨x,rfl⟩ : ∃ x', j.pt x' = x := ⟨_, x.pt_lift j hx⟩
  rw [← pt.pt_comp, ← e, pt.pt_comp]
  obtain ⟨u,hu,l,r⟩ := (i.holIsoAt_pt_of_isOpenImmersion ((Sp.map p).pt x)).exists_inverse
  obtain ⟨w,hw,hw0,hew⟩ := Sp.lift_pt hp hu l.self_of_nhds.symm
  refine ⟨j.pt ∘ w, (j.regAt_pt _).comp hw, congrArg j.pt hw0, ?_⟩
  refine EventuallyEq.trans ?_ r
  filter_upwards [hew] with z he
  rw [Function.comp_apply, Function.comp_apply, ← pt.pt_comp, ← e, pt.pt_comp,
    Function.comp_apply, ← he]
  rfl

theorem holIsoAt_pt (f : X ⟶ Y) [Etale f] (x : X.pt ℂ) :
    HolIsoAt f.pt x := by
  obtain ⟨g,hg,l,r⟩ := (f.smoothAt x.support).exists_ptSection
  refine ⟨f.regAt_pt _,g,hg,?_,r⟩
  obtain ⟨U,hU,hx,hi⟩ := f.isLocallyInjective_pt x
  have hc := f.continuous_pt.continuousAt (x := x)
  have ht : Tendsto (g ∘ f.pt) (𝓝 x) (𝓝 x) :=
    (hg.continuousAt.comp hc).tendsto.trans_eq (congrArg nhds l)
  filter_upwards [hc.tendsto.eventually r, hU.eventually_mem hx,
    ht.eventually (hU.eventually_mem hx)] with z e hz hz'
  exact hi hz' hz e

theorem EtaleAt.holIsoAt_pt (h : f.EtaleAt x.support) : HolIsoAt f.pt x := by
  obtain ⟨U,hx,he⟩ := h.nhds
  obtain ⟨x,rfl⟩ : ∃ z, U.ι.pt z = x :=
    ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  exact (U.ι.holIsoAt_pt_of_isOpenImmersion x).comp_iff.mp
    (((U.ι ≫ f).holIsoAt_pt x).congr (.of_forall fun _ => pt.pt_comp ..))

end

variable {S : Scheme.{0}} {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}
  {x : π.An s}

theorem anSectionAux {g : Y.pt ℂ → X.pt ℂ}
    (w : f ≫ π' = π)
    (hg : HolAt g (f.pt x.1)) (l : g (f.pt x.1) = x.1)
    (r : f.pt ∘ g =ᶠ[𝓝 (f.pt x.1)] id) :
    ∃ h, HolAt h (f.an w x) ∧ h (f.an w x) = x ∧
      f.an w ∘ h =ᶠ[𝓝 (f.an w x)] id ∧
      ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
  classical
  let h := fun y : π'.An s => if hy : π.pt (g y.1) = s then (⟨_,hy⟩ : π.An s) else x
  have er : ∀ᶠ y in 𝓝 (f.an w x), f.pt (g y.1) = y.1 :=
    (continuous_subtype_val.continuousAt (x := f.an w x)).tendsto.eventually r
  have eh : ∀ᶠ y in 𝓝 (f.an w x), (h y).1 = g y.1 := by
    filter_upwards [er] with y he
    have hy : π.pt (g y.1) = s := by rw [← w, pt.pt_comp, he]; exact y.2
    simp [h,hy]
  refine ⟨h,regAt_subtype.mpr ((hg.comp (f := Subtype.val) (x := f.an w x) regAt_subtype_val).congr
      (eh.mono fun _ e => e.symm)),
    Subtype.ext (eh.self_of_nhds.trans l), ?_,eh⟩
  filter_upwards [er,eh] with y er e
  exact Subtype.ext ((congrArg f.pt e).trans er)

theorem EtaleAt.holIsoAt_an (h : f.EtaleAt x.1.support)
    (w : f ≫ π' = π) : HolIsoAt (f.an w) x := by
  obtain ⟨g,hg,l,r⟩ := h.holIsoAt_pt.exists_inverse
  obtain ⟨a,ha,_,r',e⟩ := anSectionAux (x := x) w hg l.self_of_nhds r
  refine ⟨f.regAt_an w _,a,ha,?_,r'⟩
  filter_upwards [(f.continuous_an w).continuousAt.tendsto.eventually e,
    continuous_subtype_val.continuousAt.tendsto.eventually l] with _ he hl
  exact Subtype.ext (he.trans hl)

variable (f)

theorem holIsoAt_an [Etale f] (w : f ≫ π' = π) (x : π.An s) :
    HolIsoAt (f.an w) x :=
  (f.etaleAt _).holIsoAt_an w

end Scheme.Hom

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Point_SFT
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separated schemes of finite type over S

A category wrapper over `S : Scheme`, with lightweight projections.
-/
section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u
variable {X S T Y Z : Scheme.{u}}
variable {R : Type u} [CommRing R]

/-- Separated and of finite type. -/
@[mk_iff] class IsSFT (f : X ⟶ S) : Prop extends
  IsSeparated f, QuasiCompact f, LocallyOfFiniteType f

instance instIsSFTIdScheme : IsSFT (𝟙 S) where

/-- Separated schemes of finite type over S. -/
structure SFT (S : Scheme.{u}) where
  X : Scheme.{u}
  π : X ⟶ S
  [sft : IsSFT π]

namespace SFT

attribute [instance] sft

structure Hom (A B : SFT S) where
  hom : A.X ⟶ B.X
  «over» : hom ≫ B.π = A.π

attribute [reassoc (attr := simp)] Hom.over

end SFT

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Point_Cart
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product and base change for SFT schemes

Main objects and elementary API:

* `base S`: terminal; `prod A B`: product with `fst`, `snd`
* `Cart u A B`: cartesian arrow with respect to a morphism of bases `u`
* `baseChange` with chosen cartesian arrow `cart`
* `post`: change of base by postcomposing

We provide projected-product and cartesian-square calculations separately
from their pointwise counterparts (in further modules). In particular,
calculations without points may be done mainly with `simp` and the various
`ext` lemmas here.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u
variable {S T U V : Scheme.{u}} {A B C D E : SFT S}

/-! ## Terminal -/

/-! ## Product -/

/-! ## Cartesian arrows -/

@[ext] structure Cart (u : S ⟶ T) (A : SFT S) (B : SFT T) where
  hom : A.X ⟶ B.X
  pb : IsPullback hom A.π B.π u

/-! ## Base change -/

/-! ## Postcomposition -/

/-! ## Products and base change -/

/-! ## Coherence isomorphisms -/

end AlgebraicGeometry.SFT
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Proj_Defs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective space as a scheme: definitions

Foundations used e.g. in reductions to smooth projective varieties for paper 1.

* `PSpace`: projective space over ℤ, with structural map proper
* `IsProjective`, `IsQuasiProjective`: strong versions, with global embedding

Consequences such as `IsProjective.isProper` are explicit theorems, not global
instances, to limit typeclass search impact. The scheme definitions are in
universe 0 like the geometric statements elsewhere in this project.
-/

section

open CategoryTheory Limits
noncomputable section

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Absolute projective space with coordinates indexed by `ι`. -/
@[expose] def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_QC_BaseChange
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Semilinear scalar extension

`OAI.NumberTheory.Transcendence.IsBC σ f`: the module map `f` (even just given as a function)
exhibits base change along the ring hom `σ`.

This is a thin wrapper around the usual `IsBaseChange` condition, to ease
work with *varying* ring maps (e.g., to target stalks, different embeddings
of a number field, etc.). There is no need for an `Algebra` instance, nor
an action of the smaller ring on the target. Compositions, extensionality,
lifts, etc., work without mentioning tensor products or restricted scalars.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TensorProduct

universe u v w

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- The function `f` exhibits base change along the ring hom `σ`.

We quantify over `Algebra` structures (of which of course there is exactly
one compatible with `σ`) simply to avoid imposing a particular
implementation of the structure. -/
structure IsBC (σ : R →+* S) (f : M → N) : Prop where
  exists_equiv : ∀ [Algebra R S], algebraMap R S = σ →
    ∃ e : S ⊗[R] M ≃ₗ[S] N, ∀ x, e (1 ⊗ₜ[R] x) = f x

namespace IsBC

variable {σ : R →+* S} {f : M → N}

section Algebra
variable [alg : Algebra R S]

theorem of_equiv (e : S ⊗[R] M ≃ₗ[S] N) (he : ∀ x, e (1 ⊗ₜ[R] x) = f x) :
    IsBC (algebraMap R S) f where
  exists_equiv := by
    intro alg' ha
    have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun ha)
    subst alg'
    exact ⟨e, he⟩

/-- Canonical base-change equivalence. -/
def equiv (h : IsBC (algebraMap R S) f) : S ⊗[R] M ≃ₗ[S] N :=
  (h.exists_equiv rfl).choose

theorem equiv_apply (h : IsBC (algebraMap R S) f) (x : M) :
    h.equiv (1 ⊗ₜ[R] x) = f x :=
  (h.exists_equiv rfl).choose_spec x

@[simp] theorem equiv_tmul (h : IsBC (algebraMap R S) f) (s : S) (x : M) :
    h.equiv (s ⊗ₜ[R] x) = s • f x := by
  rw [← h.equiv_apply, ← map_smul, smul_tmul', smul_eq_mul, mul_one]

variable [Module R N] [IsScalarTower R S N]

theorem _root_.IsBaseChange.isBC {f : M →ₗ[R] N} (h : IsBaseChange S f) :
    IsBC (algebraMap R S) f :=
  of_equiv h.equiv (fun x => (h.equiv_tmul _ _).trans (one_smul S (f x)))

end Algebra

end IsBC

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart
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

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.IdealSheafData

instance instIsReducedSubschemeVanishingIdeal_solutions (s : Closeds X) : IsReduced (vanishingIdeal s).subscheme := by
  rw [IsReduced.iff_of_openCover _ (vanishingIdeal s).subschemeCover.openCover]
  intro U
  apply (affine_isReduced_iff _).mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

end Scheme.IdealSheafData

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MatOp
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

namespace Norms.Operator

/-- Help instance search match the uniform space underlying the operator norm. -/
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))

end Norms.Operator

section Analytic
open scoped Matrix.Norms.Operator

variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}

theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)

theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j

theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)

theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h

end Analytic
end Matrix
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

/-- Induct on multi-indices one coordinate increment at a time. -/
@[elab_as_elim] theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm

/-- The product of the coordinatewise binomial coefficients.
In particular, zero unless `k ≤ n`. -/
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose

variable (n k : σ →₀ ℕ)

@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]

end Finsupp
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Support
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Add one variable at a time. -/
@[elab_as_elim]
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

end MvPolynomial
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Sum
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal

variable {σ τ : Type*}

namespace Finsupp

@[elab_as_elim]
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..

@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)

end Finsupp
end
end
end


