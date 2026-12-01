-- Prove2me | Definitions.hex_89.hex_a4.Def_OAIQ534HG001
-- name    : OAIQ534HG001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:42:40.005757+00:00
-- url     : https://prove2.me/theorems/89a4fab6-f7d7-5a4e-9143-de0fd36e53bf
-- title:
--   Definitions bundle OAIQ534HG001 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 45 declarations of OpenAI's Lean: 11 definitions, 2 instances and 32 theorems. The definitions and types are `OAI.HarmonicCounterexample.ComplexAngular.factorialWeight`, `OAI.HarmonicCounterexample.ComplexAngular.fischer`, `OAI.HarmonicCounterexample.Construction.L`, `OAI.HarmonicCounterexample.Control.directionalPolynomial`, `OAI.HarmonicCounterexample.Control.endSLMatrixHom`, `OAI.HarmonicCounterexample.Control.endTraceFreeLieHom`, `OAI.HarmonicCounterexample.Control.linearChange`, `OAI.HarmonicCounterexample.Control.ordinaryLaplacian`, `OAI.HarmonicCounterexample.Control.realCoefficients`, `OAI.HarmonicCounterexample.Control.traceFreeEnd`, `OAI.HarmonicCounterexample.RealForm.realImagEquiv`.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Angular`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Angular.lean), [`HarmonicGrowth_ComplexHarmonics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/ComplexHarmonics.lean), [`HarmonicGrowth_LieGeneration`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/LieGeneration.lean), [`HarmonicGrowth_LieSaturation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/LieSaturation.lean), [`HarmonicGrowth_RealForms`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/RealForms.lean), [`HarmonicGrowth_SpectralSelection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/SpectralSelection.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ534HG003` and `OAIQ534HG004`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup

section
-- module Solutions.OAIQ534_HG.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieGeneration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open scoped BigOperators
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- Actual substitution of a linear coordinate motion in a polynomial. -/
def linearChange (M : Matrix ι ι 𝕜) : MvPolynomial ι 𝕜 →ₐ[𝕜] MvPolynomial ι 𝕜 :=
  aeval (fun i => ∑ j : ι,M i j • X j)

omit [DecidableEq ι] in
lemma linearChange_X (M : Matrix ι ι 𝕜) (i : ι) :
    linearChange M (X i) = ∑ j : ι,M i j • X j := aeval_X _ _

lemma linearChange_one : linearChange (1 : Matrix ι ι 𝕜) = AlgHom.id 𝕜 _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linearChange_X,Matrix.one_apply]

omit [DecidableEq ι] in
lemma linearChange_comp (M N : Matrix ι ι 𝕜) :
    (linearChange M).comp (linearChange N) = linearChange (N*M) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply,linearChange_X,map_sum,map_smul,Matrix.mul_apply,
    Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
lemma linearChange_homogeneous {l : ℕ} {P : MvPolynomial ι 𝕜}
    (hP : P.IsHomogeneous l) (M : Matrix ι ι 𝕜) : (linearChange M P).IsHomogeneous l := by
  have h := hP.aeval (fun i => ∑ j : ι,M i j • (X j : MvPolynomial ι 𝕜)) (n := 1) (by
    intro i
    apply IsHomogeneous.sum
    intro j _
    simpa only [smul_eq_C_mul] using (isHomogeneous_X 𝕜 j).C_mul (M i j))
  simpa only [linearChange,one_mul] using h

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ComplexHarmonics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
variable {σ : Type*} [Fintype σ]

/-- The bilinear Fischer form, over the actual complex polynomial algebra. -/
def factorialWeight (d : σ →₀ ℕ) : ℂ := ∏ i : σ,(d i).factorial

def fischer : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun d => factorialWeight d • lcoeff ℂ d)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

lemma fischer_monomial (d : σ →₀ ℕ) (c : ℂ) (Q : MvPolynomial σ ℂ) :
    fischer (monomial d c) Q = c*factorialWeight d*Q.coeff d := by
  change (Finsupp.linearCombination ℂ (fun e : σ →₀ ℕ =>
    factorialWeight e • lcoeff ℂ e) (single d c)) Q = _
  rw [Finsupp.linearCombination_single]
  change c*(factorialWeight d*Q.coeff d) = _
  ring

lemma fischer_apply (P Q : MvPolynomial σ ℂ) :
    fischer P Q = ∑ d ∈ P.support,P.coeff d*factorialWeight d*Q.coeff d := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,LinearMap.sum_apply,fischer_monomial]

lemma fischer_symm (P Q : MvPolynomial σ ℂ) : fischer P Q = fischer Q P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial e b =>
      simp only [fischer_monomial,coeff_monomial]
      by_cases h : d=e
      · subst e; simp only [ite_true, if_true] <;> ring
      · simp [h,Ne.symm h]
    | add Q R hq hr => simp only [map_add,LinearMap.add_apply,hq,hr]
  | add P R hp hr => simp only [map_add,LinearMap.add_apply,hp,hr]

lemma factorialWeight_add_single (d : σ →₀ ℕ) (i : σ) :
    factorialWeight (d+single i 1) = ((d i:ℂ)+1)*factorialWeight d := by
  classical
  unfold factorialWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j : σ => ((d j).factorial:ℂ)) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, (((d+single i 1 : σ →₀ ℕ) j).factorial:ℂ)) =
      ∏ j ∈ Finset.univ.erase i, ((d j).factorial:ℂ) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Ne.symm (Finset.mem_erase.1 hj).1]
  rw [he]
  simp only [Finsupp.add_apply,single_eq_same,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma fischer_mul_X (P Q : MvPolynomial σ ℂ) (i : σ) :
    fischer (P*X i) Q = fischer P (pderiv i Q) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [← pow_one (X i),← monomial_add_single,fischer_monomial,fischer_monomial,
      coeff_pderiv,factorialWeight_add_single]
    ring
  | add P R hp hr => simp only [add_mul,map_add,LinearMap.add_apply,hp,hr]

lemma factorialWeight_re (d : σ →₀ ℕ) :
    (factorialWeight d).re = ∏ i : σ,((d i).factorial:ℝ) := by
  unfold factorialWeight
  rw [← Nat.cast_prod,Complex.natCast_re,Nat.cast_prod]

lemma factorialWeight_re_pos (d : σ →₀ ℕ) : 0 < (factorialWeight d).re := by
  rw [factorialWeight_re]
  exact Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (d i)

end HarmonicCounterexample.ComplexAngular

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open scoped BigOperators
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma pderiv_commutes (P : MvPolynomial ι 𝕜) (i j : ι) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  have h : ⁅pderiv (R := 𝕜) i,pderiv (R := 𝕜) j⁆ = (0 : Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜)) := by
    apply MvPolynomial.derivation_ext
    intro a
    simp only [Derivation.commutator_apply,pderiv_X,Pi.single_apply]
    split_ifs <;> simp
  have he := congrArg (fun D : Derivation 𝕜 (MvPolynomial ι 𝕜) (MvPolynomial ι 𝕜) => D P) h
  simpa only [Derivation.commutator_apply,Derivation.zero_apply,sub_eq_zero] using he

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 V W : Type*} [Field 𝕜] [CharZero 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

def traceFreeEnd : Module.End 𝕜 W →ₗ[𝕜] Module.End 𝕜 W where
  toFun A := A-(LinearMap.trace 𝕜 W A/(Module.finrank 𝕜 W:𝕜)) • 1
  map_add' A B := by simp only [map_add,add_div,add_smul]; abel
  map_smul' c A := by
    simp only [map_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul,RingHom.id_apply]

omit [CharZero 𝕜] in
lemma traceFreeEnd_eq_self {A : Module.End 𝕜 W} (hA : LinearMap.trace 𝕜 W A = 0) :
    traceFreeEnd A = A := by simp [traceFreeEnd,hA]

lemma traceFreeEnd_lie (A B : Module.End 𝕜 W) :
    traceFreeEnd ⁅A,B⁆ = ⁅traceFreeEnd A,traceFreeEnd B⁆ := by
  rw [traceFreeEnd_eq_self (LinearMap.trace_lie A B)]
  simp only [traceFreeEnd,LinearMap.coe_mk,AddHom.coe_mk,Ring.lie_def,
    mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,smul_sub,smul_smul]
  module

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieSaturation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
variable {𝕜 ι : Type*} {L : ι → Type*}

instance piLieRing [∀ i, LieRing (L i)] : LieRing (∀ i,L i) where
  bracket x y := fun i => ⁅x i,y i⁆
  add_lie := by intros; funext i; exact add_lie _ _ _
  lie_add := by intros; funext i; exact lie_add _ _ _
  lie_self := by intros; funext i; exact lie_self _
  leibniz_lie := by intros; funext i; exact leibniz_lie _ _ _

@[simp] theorem pi_lie_apply [∀ i,LieRing (L i)] (x y : ∀ i,L i) (i : ι) :
    ⁅x,y⁆ i = ⁅x i,y i⁆ := rfl

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
open Module LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  [Fintype ι] [DecidableEq ι]

lemma trace_traceFreeEnd (X : Module.End ℂ V) : LinearMap.trace ℂ V (traceFreeEnd X)=0 := by
  have hn : (finrank ℂ V:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (finrank_pos (R:=ℂ) (M:=V))
  simp only [traceFreeEnd,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_smul,LinearMap.trace_one,smul_eq_mul]
  rw [div_mul_cancel₀ _ hn,sub_self]

def endTraceFreeLieHom : Module.End ℂ V →ₗ⁅ℂ⁆ Module.End ℂ V where
  toLinearMap := traceFreeEnd
  map_lie' := traceFreeEnd_lie _ _

/-- Actual trace-free coordinate matrices in an arbitrary basis. -/
def endSLMatrixHom (b : Basis ι ℂ V) : Module.End ℂ V →ₗ⁅ℂ⁆ SpecialLinear.sl ι ℂ where
  toLinearMap :=
    ((LinearMap.toMatrix b b).comp traceFreeEnd).codRestrict (SpecialLinear.sl ι ℂ).toSubmodule
      (fun X => by
        change Matrix.trace (LinearMap.toMatrix b b (traceFreeEnd X))=0
        rw [← LinearMap.trace_eq_matrix_trace ℂ b,trace_traceFreeEnd])
  map_lie' := by
    intro X Y
    apply Subtype.ext
    exact ((LinearMap.toMatrixAlgEquiv b).toLieEquiv.toLieHom.comp endTraceFreeLieHom).map_lie X Y

@[simp] lemma endSLMatrixHom_val (b : Basis ι ℂ V) (X : Module.End ℂ V) :
    (endSLMatrixHom b X : Matrix ι ι ℂ) = LinearMap.toMatrix b b (traceFreeEnd X) := rfl

end HarmonicCounterexample.Control

end

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Module
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance complexHomogeneous_finite (σ : Type*) [Fintype σ] (l : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule σ ℂ l) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg σ ℂ l)

lemma complexHomogeneous_finrank (σ : Type*) [Fintype σ] (l : ℕ) :
    finrank ℂ (homogeneousSubmodule σ ℂ l) = (Fintype.card σ+l-1).choose l := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have he : {d : σ →₀ ℕ | d.degree=l} =
      (↑((Finset.univ : Finset σ).finsuppAntidiag l) : Set (σ →₀ ℕ)) := by
    ext d
    have hd : d.degree=∑ i : σ,d i := Finsupp.sum_fintype d (fun _ a => a) fun _ => rfl
    simp [Finset.mem_finsuppAntidiag,hd]
  rw [he,(AddMonoidAlgebra.supportedEquivFinsupp
    (R:=ℂ) (S:=ℂ) (↑((Finset.univ : Finset σ).finsuppAntidiag l) : Set (σ →₀ ℕ))).finrank_eq]
  rw [Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe,
    Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ]

end HarmonicCounterexample.ComplexAngular

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_RealForms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial
open Matrix
open scoped BigOperators
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.RealForm
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

/-- The fixed real form of a conjugation really complexifies to the entire
complex space; this is an actual linear equivalence, not a dimension assumption. -/
def realImagEquiv : V ≃ₗ[ℝ] selfAdjoint V × selfAdjoint V where
  toFun x := (realPart x,imaginaryPart x)
  invFun x := (x.1:V)+Complex.I • (x.2:V)
  left_inv := realPart_add_I_smul_imaginaryPart
  right_inv x := by ext <;> simp
  map_add' x y := by simp
  map_smul' c x := by simp

lemma real_form_finrank [FiniteDimensional ℂ V] :
    Module.finrank ℝ (selfAdjoint V)=Module.finrank ℂ V := by
  let : FiniteDimensional ℝ (selfAdjoint V) :=
    FiniteDimensional.of_surjective realPart realPart_surjective
  have h := (realImagEquiv (V:=V)).finrank_eq
  rw [Module.finrank_prod,finrank_real_of_complex] at h
  omega

end HarmonicCounterexample.RealForm

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Angular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

def directionalPolynomial (M : Matrix ι ι 𝕜) (i : ι) :
    MvPolynomial ι 𝕜 →ₗ[𝕜] MvPolynomial ι 𝕜 :=
  ∑ j : ι,M j i • (pderiv j).toLinearMap

omit [DecidableEq ι] in
lemma directionalPolynomial_apply (M : Matrix ι ι 𝕜) (i : ι) (P : MvPolynomial ι 𝕜) :
    directionalPolynomial M i P=∑ j : ι,M j i • pderiv j P := by
  simp [directionalPolynomial]

omit [DecidableEq ι] in
lemma directionalPolynomial_mul (M : Matrix ι ι 𝕜) (i : ι) (P Q : MvPolynomial ι 𝕜) :
    directionalPolynomial M i (P*Q)=
      directionalPolynomial M i P*Q+P*directionalPolynomial M i Q := by
  simp only [directionalPolynomial_apply,pderiv_mul,smul_add,Finset.sum_add_distrib,
    smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]

lemma pderiv_linearChange (M : Matrix ι ι 𝕜) (i : ι) (P : MvPolynomial ι 𝕜) :
    pderiv i (linearChange M P)=linearChange M (directionalPolynomial M i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linearChange,directionalPolynomial_apply]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P j hp =>
    rw [map_mul,pderiv_mul,directionalPolynomial_mul,map_add,map_mul,map_mul,← hp]
    congr 1
    congr 1
    simp only [linearChange_X,map_sum,Derivation.map_smul,pderiv_X]
    simp [directionalPolynomial_apply,linearChange,Pi.single_apply]

def ordinaryLaplacian : MvPolynomial ι 𝕜 →ₗ[𝕜] MvPolynomial ι 𝕜 :=
  ∑ i : ι,(pderiv i).toLinearMap.comp (pderiv i).toLinearMap

omit [DecidableEq ι] in
lemma ordinaryLaplacian_apply (P : MvPolynomial ι 𝕜) :
    ordinaryLaplacian P=∑ i : ι,pderiv i (pderiv i P) := by simp [ordinaryLaplacian]

lemma ordinaryLaplacian_linearChange (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) :
    ordinaryLaplacian (linearChange M P)=
      linearChange M (∑ j : ι,∑ k : ι,(M*M.transpose) j k • pderiv j (pderiv k P)) := by
  simp only [ordinaryLaplacian_apply,pderiv_linearChange]
  rw [← map_sum]
  congr 1
  simp only [directionalPolynomial_apply,map_sum,Derivation.map_smul,
    smul_smul,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,pderiv_commutes]

omit [DecidableEq ι] in
lemma ordinaryLaplacian_rename {τ : Type*} [Fintype τ] (e : ι ≃ τ)
    (P : MvPolynomial ι 𝕜) :
    ordinaryLaplacian (rename e P)=rename e (ordinaryLaplacian P) := by
  classical
  simp only [ordinaryLaplacian_apply,map_sum]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_rename e.injective,pderiv_rename e.injective]

omit [DecidableEq ι] in
lemma ordinaryLaplacian_map {𝕜' : Type*} [Field 𝕜'] (f : 𝕜 →+* 𝕜')
    (P : MvPolynomial ι 𝕜) : ordinaryLaplacian (MvPolynomial.map f P)=
      MvPolynomial.map f (ordinaryLaplacian P) := by
  simp only [ordinaryLaplacian_apply,map_sum,pderiv_map]

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial
open scoped BigOperators
variable {ι : Type*}

def realCoefficients : MvPolynomial ι ℂ →ₗ[ℝ] MvPolynomial ι ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap.comp
    ((Finsupp.mapRange.linearMap Complex.reLm).comp
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap)

lemma coeff_realCoefficients (P : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (realCoefficients P).coeff d=(P.coeff d).re := rfl

lemma realCoefficients_ofReal (P : MvPolynomial ι ℝ) :
    realCoefficients (MvPolynomial.map Complex.ofRealHom P)=P := by
  ext d
  simp only [coeff_realCoefficients,coeff_map,Complex.ofRealHom_eq_coe,Complex.ofReal_re]

lemma realCoefficients_homogeneous {P : MvPolynomial ι ℂ} {l : ℕ}
    (hP : P.IsHomogeneous l) : (realCoefficients P).IsHomogeneous l := by
  intro d hd
  apply hP
  rw [coeff_realCoefficients] at hd
  intro hc
  apply hd
  simp [hc]

variable [Fintype ι]
lemma ordinaryLaplacian_realCoefficients (P : MvPolynomial ι ℂ) :
    ordinaryLaplacian (realCoefficients P)=realCoefficients (ordinaryLaplacian P) := by
  ext d
  simp only [ordinaryLaplacian_apply,map_sum,coeff_sum,coeff_realCoefficients,coeff_pderiv]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero,mul_zero,sub_zero]

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_SpectralSelection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Construction
open Module
open scoped BigOperators

abbrev L : ℕ := 49962+249


end HarmonicCounterexample.Construction

end

end OAI
end


