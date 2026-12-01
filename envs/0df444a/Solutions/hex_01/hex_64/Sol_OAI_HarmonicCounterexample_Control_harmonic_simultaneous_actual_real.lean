-- Prove2me | solution 1 for OAI.HarmonicCounterexample.Control.harmonic_simultaneous_actual_real
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T01:53:59.284442+00:00
-- url     : https://prove2.me/submissions/3f4caa35-8f6d-4e2c-98b7-5a363a8cf785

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
import Definitions.hex_1a.hex_df.Def_OAIQ534HG006

section
-- module Solutions.OAIQ534_HG.Compat
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_PolynomialControl
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter

namespace HarmonicCounterexample.Control

lemma derivative_mem_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {f : ℝ → E} {v : E} {t : ℝ} (hf : HasDerivAt f v t) (hm : ∀ x,f x ∈ S) : v ∈ S := by
  apply hS.mem_of_tendsto hf.tendsto_slope
  exact Filter.Eventually.of_forall fun x => S.smul_mem _ (S.sub_mem (hm x) (hm t))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma conjugation_derivative {g h : ℝ → A} {z : A}
    (hg : HasDerivAt g z 0) (hh : HasDerivAt h (-z) 0)
    (hg0 : g 0 = 1) (hh0 : h 0 = 1) (X : A) :
    HasDerivAt (fun t => g t*X*h t) (z*X-X*z) 0 := by
  convert (hg.mul_const X).mul hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [hg0,hh0,one_mul,mul_one,mul_neg,sub_eq_add_neg]

end HarmonicCounterexample.Control

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma rotate_zero (J : ComplexStructure ι) (R : Matrix ι ι ℝ) (hR : Rᵀ = -R) :
    (J.rotate R hR 0).matrix = J.matrix := by
  simp [rotate]

lemma rotate_hasDerivAt_zero (J : ComplexStructure ι) (R : Matrix ι ι ℝ) (hR : Rᵀ = -R) :
    HasDerivAt (fun t => (J.rotate R hR t).matrix) (R*J.matrix-J.matrix*R) 0 := by
  have hg := hasDerivAt_exp_smul_const R (0:ℝ)
  simp only [zero_smul,exp_zero,one_mul] at hg
  have hh := hasDerivAt_exp_smul_const (-R) (0:ℝ)
  simp only [smul_neg,zero_smul,neg_zero,exp_zero,one_mul] at hh
  exact HarmonicCounterexample.Control.conjugation_derivative hg hh
    (by simp) (by simp) J.matrix

end HarmonicCounterexample.Berger.ComplexStructure

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix

namespace HarmonicCounterexample.Control
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma four_square_polarization {A : Type*} [Ring A] (H X Y : A) :
    H*H-(H-2*X)*(H-2*X)-(H-2*Y)*(H-2*Y)+
      (H-2*X-2*Y)*(H-2*X-2*Y)=4*(X*Y+Y*X) := by noncomm_ring

/-- Four sign choices already extract each mixed plane product: no exponential
Walsh sum needs to be computed inside the kernel. Trace subtraction is exact. -/
lemma mixed_product_mem [CharZero 𝕜] (L : LieSubalgebra 𝕜 (Matrix ι ι 𝕜))
    (H X Y : Matrix ι ι 𝕜) (hXY : Commute X Y)
    (h0 : traceFree (H*H) ∈ L)
    (hi : traceFree ((H-2*X)*(H-2*X)) ∈ L)
    (hj : traceFree ((H-2*Y)*(H-2*Y)) ∈ L)
    (hij : traceFree ((H-2*X-2*Y)*(H-2*X-2*Y)) ∈ L) :
    traceFree (X*Y) ∈ L := by
  have h := L.add_mem (L.sub_mem (L.sub_mem h0 hi) hj) hij
  rw [← map_sub,← map_sub,← map_add,four_square_polarization] at h
  have he : (4 : Matrix ι ι 𝕜)*(X*Y+Y*X) = (8:𝕜) • (X*Y) := by
    rw [← hXY.eq]
    ext i j
    simp only [Matrix.smul_apply,mul_apply,ofNat_apply]
    simp
    simp only [Matrix.mul_apply]
    ring
  rw [he,map_smul] at h
  have h' := L.smul_mem (8:𝕜)⁻¹ h
  simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (8:𝕜) ≠ 0),one_smul] using h'

end HarmonicCounterexample.Control

end

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix

namespace HarmonicCounterexample.Control

section
open Matrix HarmonicCounterexample.Berger
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Normalizer membership on generators propagates through the genuine Lie
span by Jacobi. This is the closure step needed for torus weight filtering. -/
lemma normalizer_lieSpan {𝕜 A : Type*} [Field 𝕜] [LieRing A] [LieAlgebra 𝕜 A]
    (s : Set A) (z : A)
    (hz : ∀ x ∈ s,⁅z,x⁆ ∈ LieSubalgebra.lieSpan 𝕜 A s) :
    ∀ x ∈ LieSubalgebra.lieSpan 𝕜 A s,⁅z,x⁆ ∈ LieSubalgebra.lieSpan 𝕜 A s := by
  intro x hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => exact hz x hx
  | zero => simp
  | add x y hx hy ihx ihy =>
    simpa only [lie_add] using (LieSubalgebra.lieSpan 𝕜 A s).add_mem ihx ihy
  | smul a x hx ih =>
    simpa only [lie_smul] using (LieSubalgebra.lieSpan 𝕜 A s).smul_mem a ih
  | lie x y hx hy ihx ihy =>
    rw [leibniz_lie]
    exact (LieSubalgebra.lieSpan 𝕜 A s).add_mem
      ((LieSubalgebra.lieSpan 𝕜 A s).lie_mem ihx hy)
      ((LieSubalgebra.lieSpan 𝕜 A s).lie_mem hx ihy)

end

open Matrix HarmonicCounterexample.Berger
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
lemma traceFree_commutator_complex (A B : Matrix κ κ ℂ) :
    traceFree (A*B-B*A) = A*B-B*A := by
  simp only [traceFree,LinearMap.coe_mk,AddHom.coe_mk,trace_sub]
  rw [trace_mul_comm A B,sub_self,zero_div,zero_smul,sub_zero]

lemma commutator_traceFree_complex (A B : Matrix κ κ ℂ) :
    A*traceFree B-traceFree B*A = A*B-B*A := by
  simp only [traceFree,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  abel

/-- The actual rotation curve makes every skew angular field an infinitesimal
normalizer of the squared-complex-structure generators. The anti-representation
hypothesis is an ordinary algebraic compatibility, proved for actual polynomial
fields in `linearField_bracket`; no Lie-generation conclusion is assumed. -/
lemma square_generator_normalizer_complex
    (ρ : Matrix ι ι ℝ →ₗ[ℝ] Matrix κ κ ℂ)
    (hρ : ∀ M N,ρ (M*N-N*M) = ρ N*ρ M-ρ M*ρ N)
    (L : LieSubalgebra ℂ (Matrix κ κ ℂ))
    (hgen : ∀ J : ComplexStructure ι,traceFree (ρ J.matrix*ρ J.matrix) ∈ L)
    (R : Matrix ι ι ℝ) (hR : Rᵀ = -R) (J : ComplexStructure ι) :
    ⁅ρ R,traceFree (ρ J.matrix*ρ J.matrix)⁆ ∈ L := by
  let c := ρ.toContinuousLinearMap
  have hc : HasDerivAt (fun t => ρ (J.rotate R hR t).matrix)
      (ρ (R*J.matrix-J.matrix*R)) 0 :=
    c.hasFDerivAt.comp_hasDerivAt 0 (J.rotate_hasDerivAt_zero R hR)
  have hs := hc.mul hc
  simp only [J.rotate_zero] at hs
  let tf := ((traceFree (𝕜 := ℂ) (ι := κ)).restrictScalars ℝ).toContinuousLinearMap
  have ht := tf.hasFDerivAt.comp_hasDerivAt 0 hs
  have hval : traceFree (ρ (R*J.matrix-J.matrix*R)*ρ J.matrix+
      ρ J.matrix*ρ (R*J.matrix-J.matrix*R)) =
      -(ρ R*traceFree (ρ J.matrix*ρ J.matrix)-traceFree (ρ J.matrix*ρ J.matrix)*ρ R) := by
    rw [hρ]
    have he : (ρ J.matrix*ρ R-ρ R*ρ J.matrix)*ρ J.matrix+
        ρ J.matrix*(ρ J.matrix*ρ R-ρ R*ρ J.matrix) =
        (ρ J.matrix*ρ J.matrix)*ρ R-ρ R*(ρ J.matrix*ρ J.matrix) := by noncomm_ring
    rw [he,traceFree_commutator_complex,commutator_traceFree_complex]
    noncomm_ring
  have hd : HasDerivAt (fun t => traceFree (ρ (J.rotate R hR t).matrix*
      ρ (J.rotate R hR t).matrix))
      (-(ρ R*traceFree (ρ J.matrix*ρ J.matrix)-traceFree (ρ J.matrix*ρ J.matrix)*ρ R)) 0 := by
    change HasDerivAt (fun t => traceFree (ρ (J.rotate R hR t).matrix*
      ρ (J.rotate R hR t).matrix)) _ 0 at ht
    change HasDerivAt _ (traceFree (ρ (R*J.matrix-J.matrix*R)*ρ J.matrix+
      ρ J.matrix*ρ (R*J.matrix-J.matrix*R))) 0 at ht
    rw [hval] at ht
    exact ht
  have hm := derivative_mem_submodule (L.toSubmodule.restrictScalars ℝ)
    (L.toSubmodule.restrictScalars ℝ).closed_of_finiteDimensional hd
    (fun t => hgen (J.rotate R hR t))
  change ρ R*traceFree (ρ J.matrix*ρ J.matrix)-traceFree (ρ J.matrix*ρ J.matrix)*ρ R ∈ L
  have hn := L.neg_mem hm
  change -(-(ρ R*traceFree (ρ J.matrix*ρ J.matrix)-traceFree (ρ J.matrix*ρ J.matrix)*ρ R)) ∈ L at hn
  simpa only [neg_neg] using hn

end HarmonicCounterexample.Control

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {s : ℕ}

lemma triple_split_ij (i j k : Fin s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ε β : Bool) : splitMatrix (triple i j k) (signedIndex i ε) (signedIndex j β) = -1/2 := by
  cases ε <;> cases β <;>
    norm_num [splitMatrix,triple,reindex,block,signedIndex,coordinatePlane,coordinateSign,
      Equiv.swap_apply_def,Matrix.submatrix,Matrix.one_apply,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inl.injEq,Sum.inr.injEq,
      hij,hik,hjk,hij.symm,hik.symm,hjk.symm]

lemma triple_split_ik (i j k : Fin s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ε γ : Bool) : splitMatrix (triple i j k) (signedIndex i ε) (signedIndex k γ) =
      -Complex.I*coordinateSign (signedIndex i ε)/2 := by
  cases ε <;> cases γ <;>
    norm_num [splitMatrix,triple,reindex,block,signedIndex,coordinatePlane,coordinateSign,
      Equiv.swap_apply_def,Matrix.submatrix,Matrix.one_apply,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inl.injEq,Sum.inr.injEq,
      hij,hik,hjk,hij.symm,hik.symm,hjk.symm] <;> ring

lemma triple_split_ji (i j k : Fin s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ε β : Bool) : splitMatrix (triple i j k) (signedIndex j β) (signedIndex i ε) = 1/2 := by
  cases ε <;> cases β <;>
    norm_num [splitMatrix,triple,reindex,block,signedIndex,coordinatePlane,coordinateSign,
      Equiv.swap_apply_def,Matrix.submatrix,Matrix.one_apply,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inl.injEq,Sum.inr.injEq,
      hij,hik,hjk,hij.symm,hik.symm,hjk.symm]

lemma triple_split_ki (i j k : Fin s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ε γ : Bool) : splitMatrix (triple i j k) (signedIndex k γ) (signedIndex i ε) =
      -Complex.I*coordinateSign (signedIndex i ε)/2 := by
  cases ε <;> cases γ <;>
    norm_num [splitMatrix,triple,reindex,block,signedIndex,coordinatePlane,coordinateSign,
      Equiv.swap_apply_def,Matrix.submatrix,Matrix.one_apply,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inl.injEq,Sum.inr.injEq,
      hij,hik,hjk,hij.symm,hik.symm,hjk.symm] <;> ring

lemma splitMatrix_square (J : ComplexStructure (Fin s ⊕ Fin s)) :
    splitMatrix J*splitMatrix J = -1 := by
  have hj : complexMatrix J*complexMatrix J = -1 := by
    have h := congrArg (Complex.ofRealHom.mapMatrix : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ →+* Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ) J.square
    rw [map_mul,map_neg,map_one] at h
    change complexMatrix J*complexMatrix J = -1 at h
    exact h
  rw [splitMatrix_eq]
  calc
    (splitChange s*complexMatrix J*unsplitChange s)*
        (splitChange s*complexMatrix J*unsplitChange s) =
        splitChange s*(complexMatrix J*complexMatrix J)*unsplitChange s := by
      simp only [mul_assoc,← mul_assoc (unsplitChange s) (splitChange s),unsplit_split,one_mul]
    _ = -1 := by rw [hj,mul_neg,mul_one,neg_mul,split_unsplit]

lemma splitFieldMatrix_mul (M N : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) :
    splitFieldMatrix (M*N) = splitFieldMatrix M*splitFieldMatrix N := by
  have hf : (M*N).map Complex.ofReal = M.map Complex.ofReal*N.map Complex.ofReal := by
    exact (Complex.ofRealHom.mapMatrix : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ →+*
      Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℂ).map_mul M N
  change splitChange s*(M*N).map Complex.ofReal*unsplitChange s =
    (splitChange s*M.map Complex.ofReal*unsplitChange s)*
    (splitChange s*N.map Complex.ofReal*unsplitChange s)
  rw [hf]
  simp only [mul_assoc,← mul_assoc (unsplitChange s) (splitChange s),unsplit_split,one_mul]

lemma splitFieldMatrix_torus (r : Fin s → ℝ) :
    splitFieldMatrix (torusMatrix r) =
      diagonal (fun a => Complex.I*coordinateSign a*(r (coordinatePlane a):ℂ)) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  all_goals
    change (splitChange s*(torusMatrix r).map Complex.ofReal*unsplitChange s) _ _ = _
    simp [splitChange,unsplitChange,torusMatrix,Matrix.mul_apply,Fintype.sum_sum_type,
      Matrix.one_apply,diagonal_apply,coordinateSign,coordinatePlane]
  all_goals by_cases hab : a = b <;> simp [hab]
  all_goals ring_nf

end HarmonicCounterexample.Berger.ComplexStructure

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

end

section
open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

namespace HarmonicCounterexample.Control

section
open scoped BigOperators
open Matrix MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma linearField_diagonal_monomial (d : ι → 𝕜) (ν : ι →₀ ℕ) (c : 𝕜) :
    linearField (diagonal d) (monomial ν c) = (∑ i : ι,d i*(ν i:𝕜)) • monomial ν c := by
  rw [linearField_apply]
  simp only [diagonal_apply,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true,
    X_mul_pderiv_monomial,← Nat.cast_smul_eq_nsmul 𝕜,smul_smul,Finset.sum_smul]

lemma linearField_square_first (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) :
    (∑ i : ι,∑ j : ι,M i j • (linearField M (X j)*pderiv i P)) = linearField (M*M) P := by
  rw [linearField_apply]
  simp only [linearField_X,Matrix.mul_apply,Finset.sum_smul,Finset.sum_mul,Finset.smul_sum,
    smul_mul_assoc,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Exact second-order formula: there is no implicit harmonic projection and
no omitted first-order term. -/
lemma linearField_square (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) :
    linearField M (linearField M P) = linearField (M*M) P+
      ∑ i : ι,∑ j : ι,M i j • (X j*linearField M (pderiv i P)) := by
  have hleib (A B : MvPolynomial ι 𝕜) : linearField M (A*B) =
      linearField M A*B+A*linearField M B := by
    simpa only [smul_eq_mul,mul_comm,add_comm] using (linearField M).leibniz A B
  conv_lhs => rw [linearField_apply M P]
  simp only [map_sum,Derivation.map_smul,hleib,smul_add,Finset.sum_add_distrib]
  rw [linearField_square_first]

lemma linearField_neg_one (P : MvPolynomial ι 𝕜) {l : ℕ} (hP : P.IsHomogeneous l) :
    linearField (-1 : Matrix ι ι 𝕜) P = -(l:𝕜) • P := by
  have he : (-1 : Matrix ι ι 𝕜) = diagonal (fun _ => -1) := by ext i j; by_cases h : i = j <;> simp [h]
  rw [he,linearField_apply]
  simp only [diagonal_apply,ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true,
    neg_one_smul,Finset.sum_neg_distrib]
  rw [hP.sum_X_mul_pderiv]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜,neg_smul]

omit [Fintype ι] [DecidableEq ι] in
lemma homogeneousBasis_repr (l : ℕ) (P : homogeneousSubmodule ι 𝕜 l) (d : MonomialIndex ι l) :
    (homogeneousBasis l).repr P d = P.1.coeff d.1 := rfl

omit [Fintype ι] in
lemma homogeneousBasis_val (l : ℕ) (d : MonomialIndex ι l) :
    ((homogeneousBasis (𝕜 := 𝕜) l) d).1 = monomial d.1 1 := by
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = l
  · have h := (homogeneousBasis (𝕜 := 𝕜) l).repr_self d
    have h' := DFunLike.congr_fun h ⟨e,he⟩
    change ((homogeneousBasis (𝕜 := 𝕜) l) d).1.coeff e = (Finsupp.single d (1:𝕜)) ⟨e,he⟩ at h'
    simpa only [Finsupp.single_apply,Subtype.ext_iff,coeff_monomial] using h'
  · have hP := ((homogeneousBasis (𝕜 := 𝕜) l) d).property
    have hzero := hP.coeff_eq_zero he
    have hne : d.1 ≠ e := fun hd => he (hd ▸ d.2)
    simp [hzero,coeff_monomial,hne]

lemma homogeneousField_bracket (l : ℕ) (M N : Matrix ι ι 𝕜) :
    homogeneousField l (M*N-N*M) = homogeneousField l N*homogeneousField l M-
      homogeneousField l M*homogeneousField l N := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  have h := DFunLike.congr_fun (linearField_bracket N M) P.1
  exact h.symm

lemma homogeneousMatrix_apply (l : ℕ) (M : Matrix ι ι 𝕜) (μ ν : MonomialIndex ι l) :
    homogeneousMatrix l M μ ν = (linearField M (monomial ν.1 1)).coeff μ.1 := by
  change (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l) (homogeneousField l M)) μ ν = _
  rw [LinearMap.toMatrix_apply]
  rw [homogeneousBasis_repr]
  change (linearField M ((homogeneousBasis l) ν).1).coeff μ.1 = _
  rw [homogeneousBasis_val]

lemma homogeneousMatrix_square_apply (l : ℕ) (M : Matrix ι ι 𝕜) (μ ν : MonomialIndex ι l) :
    (homogeneousMatrix l M*homogeneousMatrix l M) μ ν =
      (linearField M (linearField M (monomial ν.1 1))).coeff μ.1 := by
  change ((LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l)) (homogeneousField l M)*
    (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l)) (homogeneousField l M)) μ ν = _
  rw [← LinearMap.toMatrix_mul,LinearMap.toMatrix_apply,homogeneousBasis_repr]
  change (linearField M (linearField M ((homogeneousBasis l) ν).1)).coeff μ.1 = _
  rw [homogeneousBasis_val]

lemma homogeneousMatrix_bracket (l : ℕ) (M N : Matrix ι ι 𝕜) :
    homogeneousMatrix l (M*N-N*M) = homogeneousMatrix l N*homogeneousMatrix l M-
      homogeneousMatrix l M*homogeneousMatrix l N := by
  change (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l))
    (homogeneousField l (M*N-N*M)) = _
  rw [homogeneousField_bracket]
  calc
    _ = (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l))
        (homogeneousField l N*homogeneousField l M)-
      (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l))
        (homogeneousField l M*homogeneousField l N) :=
      map_sub (LinearMap.toMatrix (homogeneousBasis l) (homogeneousBasis l)) _ _
    _ = _ := by rw [LinearMap.toMatrix_mul,LinearMap.toMatrix_mul]; rfl

lemma homogeneousMatrix_diagonal (l : ℕ) (d : ι → 𝕜) :
    homogeneousMatrix l (diagonal d) = diagonal (fun ν : MonomialIndex ι l => ∑ i,d i*(ν.1 i:𝕜)) := by
  ext μ ν
  rw [homogeneousMatrix_apply,linearField_diagonal_monomial,coeff_smul,coeff_monomial]
  by_cases h : μ = ν
  · subst μ; simp
  · have hn : ν.1 ≠ μ.1 := fun he => h (Subtype.ext he.symm)
    simp [h,hn]

end

open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
variable {s : ℕ}

lemma angularRepresentation_bracket (l : ℕ)
    (M N : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) :
    angularRepresentation l (M*N-N*M) =
      angularRepresentation l N*angularRepresentation l M-
      angularRepresentation l M*angularRepresentation l N := by
  change homogeneousMatrix l (splitFieldMatrix (M*N-N*M)) = _
  rw [map_sub,splitFieldMatrix_mul,splitFieldMatrix_mul,homogeneousMatrix_bracket]
  rfl

lemma angularRepresentation_torus (l : ℕ) (r : Fin s → ℝ) :
    angularRepresentation l (torusMatrix r) = diagonal
      (fun ν : MonomialIndex (Fin s ⊕ Fin s) l =>
        Complex.I*∑ i : Fin s,(r i:ℂ)*monomialWeight ν.1 i) := by
  change homogeneousMatrix l (splitFieldMatrix (torusMatrix r)) = _
  rw [splitFieldMatrix_torus,homogeneousMatrix_diagonal]
  congr 1
  funext ν
  simp only [Fintype.sum_sum_type,coordinateSign,coordinatePlane,Sum.elim_inl,Sum.elim_inr,
    monomialWeight,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,id_eq]
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma angularRepresentation_plane (l : ℕ) (i : Fin s) :
    angularRepresentation l (torusMatrix (Pi.single i 1)) =
      diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l => Complex.I*monomialWeight ν.1 i) := by
  rw [angularRepresentation_torus]
  congr 1
  funext ν
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

end HarmonicCounterexample.Control

end

open Matrix
open scoped BigOperators
open scoped Topology
open Filter
open Matrix
open scoped BigOperators
open Matrix MvPolynomial

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s : ℕ}

lemma angularLie_generator (l : ℕ) (J : ComplexStructure (Fin s ⊕ Fin s)) :
    traceFree (angularRepresentation l J.matrix*angularRepresentation l J.matrix) ∈ angularLie l :=
  LieSubalgebra.subset_lieSpan (Set.mem_range_self J)

lemma angularLie_normalizer (l : ℕ)
    (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) (hR : Rᵀ = -R)
    (X : Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ)
    (hX : X ∈ angularLie l) : ⁅angularRepresentation l R,X⁆ ∈ angularLie l := by
  apply normalizer_lieSpan _ (angularRepresentation l R) ?_ X hX
  rintro _ ⟨J,rfl⟩
  exact square_generator_normalizer_complex (angularRepresentation l)
    (angularRepresentation_bracket l) (angularLie l) (angularLie_generator l) R hR J

lemma angularLie_weight_normalizer (l : ℕ) (i : Fin s)
    (X : Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ)
    (hX : X ∈ angularLie l) :
    ⁅diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l => monomialWeight ν.1 i),X⁆ ∈ angularLie l := by
  have h := angularLie_normalizer l (torusMatrix (Pi.single i 1))
    (torusMatrix_skew _) X hX
  have ht := (angularLie l).smul_mem (-Complex.I) h
  rw [← smul_lie,angularRepresentation_plane] at ht
  have hd : (-Complex.I) • diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l =>
      Complex.I*monomialWeight ν.1 i) =
      diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l => monomialWeight ν.1 i) := by
    ext μ ν
    by_cases hμ : μ = ν <;> simp [hμ,← mul_assoc]
  rwa [hd] at ht

lemma torusRepresentation_flip (l : ℕ) (r q : Fin s → ℝ) :
    torusRepresentation l (r-(2:ℝ) • q) = torusRepresentation l r-2*torusRepresentation l q := by
  rw [map_sub,map_smul,two_smul ℝ,two_mul]

lemma angularLie_mixed_torus (l : ℕ) (i j : Fin s) (hij : i ≠ j) :
    traceFree (torusRepresentation l (Pi.single i 1)*torusRepresentation l (Pi.single j 1)) ∈
      angularLie l := by
  let r : Fin s → ℝ := fun _ => 1
  let p : Fin s → ℝ := Pi.single i 1
  let q : Fin s → ℝ := Pi.single j 1
  have hr : ∀ a,r a*r a = 1 := by intro a; simp [r]
  have hp : ∀ a,(r-(2:ℝ) • p) a*(r-(2:ℝ) • p) a = 1 := by
    intro a
    by_cases ha : a = i <;> norm_num [r,p,Pi.single_apply,ha,eq_comm]
  have hq : ∀ a,(r-(2:ℝ) • q) a*(r-(2:ℝ) • q) a = 1 := by
    intro a
    by_cases ha : a = j <;> norm_num [r,q,Pi.single_apply,ha,eq_comm]
  have hpq : ∀ a,(r-(2:ℝ) • p-(2:ℝ) • q) a*(r-(2:ℝ) • p-(2:ℝ) • q) a = 1 := by
    intro a
    by_cases hi : a = i <;> by_cases hj : a = j <;>
      norm_num [r,p,q,Pi.single_apply,hi,hj,eq_comm] <;> simp_all
    all_goals norm_num
  have hc : Commute (torusRepresentation l p) (torusRepresentation l q) := by
    change Commute (angularRepresentation l (torusMatrix p)) (angularRepresentation l (torusMatrix q))
    rw [angularRepresentation_torus,angularRepresentation_torus]
    exact Matrix.commute_diagonal _ _
  apply mixed_product_mem (angularLie l) (torusRepresentation l r)
    (torusRepresentation l p) (torusRepresentation l q) hc
  · exact angularLie_generator l (signedStructure r hr)
  · convert angularLie_generator l (signedStructure (r-(2:ℝ) • p) hp) using 1
    all_goals try with_reducible_and_instances rfl
    change _ = traceFree (torusRepresentation l (r-(2:ℝ) • p)*torusRepresentation l (r-(2:ℝ) • p))
    rw [torusRepresentation_flip]
  · convert angularLie_generator l (signedStructure (r-(2:ℝ) • q) hq) using 1
    all_goals try with_reducible_and_instances rfl
    change _ = traceFree (torusRepresentation l (r-(2:ℝ) • q)*torusRepresentation l (r-(2:ℝ) • q))
    rw [torusRepresentation_flip]
  · convert angularLie_generator l (signedStructure (r-(2:ℝ) • p-(2:ℝ) • q) hpq) using 1
    all_goals try with_reducible_and_instances rfl
    change _ = traceFree (torusRepresentation l (r-(2:ℝ) • p-(2:ℝ) • q)*torusRepresentation l (r-(2:ℝ) • p-(2:ℝ) • q))
    rw [torusRepresentation_flip,torusRepresentation_flip]

lemma angularLie_pair_weight (l : ℕ) (i j : Fin s) (hij : i ≠ j) :
    traceFree (diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l =>
      monomialWeight ν.1 i*monomialWeight ν.1 j)) ∈ angularLie l := by
  have h := angularLie_mixed_torus l i j hij
  change traceFree (angularRepresentation l (torusMatrix (Pi.single i 1))*
    angularRepresentation l (torusMatrix (Pi.single j 1))) ∈ _ at h
  rw [angularRepresentation_plane,angularRepresentation_plane,diagonal_mul_diagonal] at h
  have he : diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l =>
      (Complex.I*monomialWeight ν.1 i)*(Complex.I*monomialWeight ν.1 j)) =
      -diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l => monomialWeight ν.1 i*monomialWeight ν.1 j) := by
    rw [diagonal_neg]
    congr 1
    funext ν
    calc
      _ = Complex.I^2*(monomialWeight ν.1 i*monomialWeight ν.1 j) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [he,map_neg] at h
  have hn := (angularLie l).neg_mem h
  change -(-traceFree _) ∈ angularLie l at hn
  simpa only [neg_neg] using hn

lemma angularLie_pair_normalizer (l : ℕ) (i j : Fin s) (hij : i ≠ j)
    (X : Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ)
    (hX : X ∈ angularLie l) :
    ⁅diagonal (fun ν : MonomialIndex (Fin s ⊕ Fin s) l =>
      monomialWeight ν.1 i*monomialWeight ν.1 j),X⁆ ∈ angularLie l := by
  have h := (angularLie l).neg_mem ((angularLie l).lie_mem hX (angularLie_pair_weight l i j hij))
  change -(X*traceFree _-traceFree _*X) ∈ angularLie l at h
  rw [commutator_traceFree_complex] at h
  change _*X-X*_ ∈ angularLie l
  simpa only [neg_sub] using h

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieGeneration
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma bracket_diagonal_apply (d : ι → 𝕜) (X : Matrix ι ι 𝕜) (i j : ι) :
    ⁅diagonal d,X⁆ i j = (d i-d j)*X i j := by
  rw [Ring.lie_def,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

lemma filterEntry_apply (d : ι → 𝕜) (p q i j a b : ι) (X : Matrix ι ι 𝕜) :
    filterEntry d p q i j X a b =
      ((d p-d q)-(d i-d j))⁻¹*((d a-d b)-(d i-d j))*X a b := by
  simp only [filterEntry,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,bracket_diagonal_apply]
  ring

lemma normalize_entry (L : LieSubalgebra 𝕜 (Matrix ι ι 𝕜))
    {p q : ι} {a : 𝕜} (ha : a ≠ 0) (h : single p q a ∈ L) :
    single p q (1:𝕜) ∈ L := by
  have h' := L.smul_mem a⁻¹ h
  simpa only [smul_single,smul_eq_mul,inv_mul_cancel₀ ha] using h'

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

namespace HarmonicCounterexample.Control
variable {𝕜 ι : Type*} [Field 𝕜] [CharZero 𝕜]

/-- The joint weight differences of the diagonal quadratic operators are
injective as soon as the shift has three nonzero coordinates. -/
theorem weight_separation (δ v : ι → 𝕜)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : δ a ≠ 0) (hb : δ b ≠ 0) (hc : δ c ≠ 0)
    (h : ∀ i j, i ≠ j → v i * δ j + v j * δ i = 0) : v = 0 := by
  have hab' := h a b hab
  have hac' := h a c hac
  have hbc' := h b c hbc
  have hva : v a = 0 := by
    have he : (2:𝕜) * δ b * δ c * v a = 0 := by
      linear_combination δ c * hab' + δ b * hac' - δ a * hbc'
    exact (mul_eq_zero.1 he).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hb) hc)
  funext i
  by_cases hi : i = a
  · simpa [hi] using hva
  · have he := h i a hi
    simpa only [hva,zero_mul,add_zero,mul_eq_zero,ha,or_false,Pi.zero_apply] using he

/-- The exact joint eigenvalues in manuscript (control-block-eigenvalues). -/
theorem joint_weight_injective (δ : ι → 𝕜)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : δ a ≠ 0) (hb : δ b ≠ 0) (hc : δ c ≠ 0)
    {ν μ : ι → 𝕜}
    (h : ∀ i j, i ≠ j →
      ν i*δ j+ν j*δ i+δ i*δ j = μ i*δ j+μ j*δ i+δ i*δ j) : ν = μ := by
  have hz := weight_separation δ (ν-μ) a b c hab hac hbc ha hb hc (by
    intro i j hij
    have he := h i j hij
    change (ν i-μ i)*δ j+(ν j-μ j)*δ i = 0
    linear_combination he)
  exact sub_eq_zero.1 hz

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

namespace HarmonicCounterexample.Control
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma bracket_units (a b c : ι) (h : a ≠ c) :
    ⁅single c b (1:𝕜),single b a (1:𝕜)⁆ = single c a 1 := by
  rw [Ring.lie_def,single_mul_single_same,single_mul_single_of_ne (1:𝕜) b a c h (1:𝕜)]
  simp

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

namespace HarmonicCounterexample.Control
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- On the extreme weight layer there is no opposite pair. Equality of torus
weight and total polynomial degree therefore determines the actual monomial,
even among all (not necessarily harmonic) monomials. -/
theorem extreme_weight_unique (d e : ι ⊕ ι → ℕ)
    (he : ∀ i,e (.inl i) = 0 ∨ e (.inr i) = 0)
    (hdeg : ∑ a,d a = ∑ a,e a)
    (hweight : ∀ i,(d (.inl i):ℤ)-d (.inr i) = e (.inl i)-e (.inr i)) : d = e := by
  have hle : ∀ a,e a ≤ d a := by
    intro a
    rcases a with i | i <;> have hw := hweight i <;> rcases he i with h | h <;> omega
  have hsum := (Finset.sum_eq_sum_iff_of_le (fun a (_ : a ∈ Finset.univ) => hle a)).1 hdeg.symm
  exact funext fun a => (hsum a (Finset.mem_univ a)).symm

omit [Fintype ι] in
/-- At a three-coordinate shift, linear torus differences and pairwise
quadratic torus differences distinguish an extreme-to-extreme entry from
EVERY other matrix entry. Thus weight multiplicities in the interior cannot
silently turn a block into a rank-one operator. -/
theorem extreme_joint_separation
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {μ : Type*} (w : μ → ι → 𝕜) (p q : μ)
    (hp : ∀ x,w x = w p → x = p) (hq : ∀ x,w x = w q → x = q)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : w p a-w q a ≠ 0) (hb : w p b-w q b ≠ 0) (hc : w p c-w q c ≠ 0)
    (x y : μ) (hxy : (x,y) ≠ (p,q)) :
    (∃ i,w p i-w q i ≠ w x i-w y i) ∨
    ∃ i j,i ≠ j ∧ w p i*w p j-w q i*w q j ≠ w x i*w x j-w y i*w y j := by
  by_contra! h
  have hδ : w x = w y+(w p-w q) := by
    funext i
    have ht := h.1 i
    change w x i = w y i+(w p i-w q i)
    linear_combination -ht
  have hpδ : w p = w q+(w p-w q) := by abel
  have hy : w y = w q := by
    apply joint_weight_injective (w p-w q) a b c hab hac hbc ha hb hc
    intro i j hij
    have ht := h.2 i j hij
    rw [hδ,hpδ] at ht
    simp only [Pi.add_apply,Pi.sub_apply] at ht ⊢
    linear_combination -ht
  exact hxy (Prod.ext (hp x (by rw [hδ,hy,← hpδ])) (hq y hy))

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

namespace HarmonicCounterexample.Control
variable {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
lemma filterEntry_mem_normalizer (L : LieSubalgebra 𝕜 (Matrix ι ι 𝕜))
    {d : ι → 𝕜} (hd : ∀ X ∈ L, ⁅diagonal d,X⁆ ∈ L) (p q i j : ι)
    {X : Matrix ι ι 𝕜} (hX : X ∈ L) : filterEntry d p q i j X ∈ L :=
  L.smul_mem _ (L.sub_mem (hd X hX) (L.smul_mem _ hX))

/-- Finite joint-eigenvalue interpolation isolates a genuine directed matrix
entry. Zeros of the input require no spectral separation. This is the precise
linear-algebra step used after the torus Fourier projection in the manuscript. -/
theorem isolate_entry_normalizers (L : LieSubalgebra 𝕜 (Matrix ι ι 𝕜))
    (d : κ → ι → 𝕜) (hd : ∀ a X, X ∈ L → ⁅diagonal (d a),X⁆ ∈ L)
    {X : Matrix ι ι 𝕜} (hX : X ∈ L) (p q : ι)
    (hsep : ∀ i j, (i,j) ≠ (p,q) → X i j ≠ 0 →
      ∃ a, d a p-d a q ≠ d a i-d a j) :
    single p q (X p q) ∈ L := by
  have construct (s : Finset (ι×ι)) (hs : (p,q) ∉ s) :
      ∃ Z : Matrix ι ι 𝕜, Z ∈ L ∧ Z p q = X p q ∧
        (∀ i j,X i j = 0 → Z i j = 0) ∧ (∀ r ∈ s,Z r.1 r.2 = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨X,hX,rfl,fun _ _ h => h,by simp⟩
    | @insert r s hr ih =>
      obtain ⟨Z,hZ,ht,hz,hsz⟩ := ih (fun h => hs (Finset.mem_insert_of_mem h))
      by_cases hxr : X r.1 r.2 = 0
      · exact ⟨Z,hZ,ht,hz,fun z h => (Finset.mem_insert.1 h).elim
          (fun h => h ▸ hz r.1 r.2 hxr) (hsz z)⟩
      · obtain ⟨a,ha⟩ := hsep r.1 r.2 (by
          intro he; exact hs (he ▸ Finset.mem_insert_self r s)) hxr
        refine ⟨filterEntry (d a) p q r.1 r.2 Z,filterEntry_mem_normalizer L (hd a) p q _ _ hZ,?_,?_,?_⟩
        · rw [filterEntry_apply,inv_mul_cancel₀ (sub_ne_zero.2 ha),one_mul,ht]
        · intro i j hij
          rw [filterEntry_apply,hz i j hij,mul_zero]
        · intro z hz'
          rcases Finset.mem_insert.1 hz' with rfl | hzs
          · rw [filterEntry_apply,sub_self,mul_zero,zero_mul]
          · rw [filterEntry_apply,hsz z hzs,mul_zero]
  obtain ⟨Z,hZ,ht,_,hz⟩ := construct (Finset.univ.erase (p,q)) (Finset.notMem_erase _ _)
  have he : Z = single p q (X p q) := by
    ext i j
    by_cases hij : (i,j) = (p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
      simpa using ht
    · have hs : single p q (X p q) i j = 0 :=
        Matrix.single_apply_of_ne p q (X p q) i j (fun h => hij (Prod.ext h.1.symm h.2.symm))
      exact (hz (i,j) (Finset.mem_erase.2 ⟨hij,Finset.mem_univ _⟩)).trans hs.symm
  exact he ▸ hZ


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

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s l : ℕ}

lemma extreme_monomial_weight_unique (ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hν : ExtremeMonomial ν) (μ : MonomialIndex (Fin s ⊕ Fin s) l)
    (hw : monomialWeight μ.1 = monomialWeight ν.1) : μ = ν := by
  apply Subtype.ext
  apply DFunLike.ext'
  apply extreme_weight_unique (fun a => μ.1 a) (fun a => ν.1 a) hν
  · have hm : μ.1.degree = ∑ a,μ.1 a := Finsupp.sum_fintype μ.1 (fun _ a => a) (fun _ => rfl)
    have hn : ν.1.degree = ∑ a,ν.1 a := Finsupp.sum_fintype ν.1 (fun _ a => a) (fun _ => rfl)
    rw [← hm,← hn,μ.2,ν.2]
  · intro i
    have hi := congrFun hw i
    change (μ.1 (.inl i):ℂ)-μ.1 (.inr i) = (ν.1 (.inl i):ℂ)-ν.1 (.inr i) at hi
    exact_mod_cast hi

/-- Every nonzero actual extreme-to-extreme coefficient at a shift with three
nonzero coordinates yields a matrix unit in the actual angular Lie algebra. -/
theorem angularLie_extreme_entry
    (X : Matrix (MonomialIndex (Fin s ⊕ Fin s) l) (MonomialIndex (Fin s ⊕ Fin s) l) ℂ)
    (hX : X ∈ angularLie l) (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hμ : ExtremeMonomial μ) (hν : ExtremeMonomial ν)
    (a b c : Fin s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : monomialWeight μ.1 a-monomialWeight ν.1 a ≠ 0)
    (hb : monomialWeight μ.1 b-monomialWeight ν.1 b ≠ 0)
    (hc : monomialWeight μ.1 c-monomialWeight ν.1 c ≠ 0)
    (he : X μ ν ≠ 0) : single μ ν (1:ℂ) ∈ angularLie l := by
  let d : Fin s ⊕ {ij : Fin s × Fin s // ij.1 ≠ ij.2} →
      MonomialIndex (Fin s ⊕ Fin s) l → ℂ := Sum.elim
    (fun i p => monomialWeight p.1 i)
    (fun ij p => monomialWeight p.1 ij.1.1*monomialWeight p.1 ij.1.2)
  have hd : ∀ i Z,Z ∈ angularLie (s := s) l → ⁅diagonal (d i),Z⁆ ∈ angularLie l := by
    rintro (i | ij) Z hZ
    · exact angularLie_weight_normalizer l i Z hZ
    · exact angularLie_pair_normalizer l ij.1.1 ij.1.2 ij.2 Z hZ
  apply normalize_entry (angularLie l) he
  apply isolate_entry_normalizers (angularLie l) d hd hX μ ν
  intro p q hpq _
  have hs := extreme_joint_separation (fun p : MonomialIndex (Fin s ⊕ Fin s) l =>
    monomialWeight p.1) μ ν (extreme_monomial_weight_unique μ hμ)
    (extreme_monomial_weight_unique ν hν) a b c hab hac hbc ha hb hc p q hpq
  rcases hs with ⟨i,hi⟩ | ⟨i,j,hij,hij'⟩
  · exact ⟨.inl i,hi⟩
  · exact ⟨.inr ⟨(i,j),hij⟩,hij'⟩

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

namespace HarmonicCounterexample.Control
open Finsupp
variable {ι : Type*} [DecidableEq ι]

/-- A deficit of two forces both differentiated variables. Natural truncated
subtraction is handled rather than tacitly converted to a Laurent model. -/
lemma split_forces_derivatives (ν : ι →₀ ℕ) (i j k a b c d : ι)
    (hn : 2 ≤ ν i) (hij : i ≠ j) (hik : i ≠ k)
    (he : secondExponent ν a b c d = secondExponent ν i i j k) : a = i ∧ b = i := by
  have h := congrArg (fun f : ι →₀ ℕ => f i) he
  by_cases ha : a = i <;> by_cases hb : b = i
  · exact ⟨ha,hb⟩
  all_goals
    simp only [secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
      ite_eq_right hij.symm,ite_eq_right hik.symm,ha,hb,ite_true, if_true,ite_false, if_false,zero_add,
      Nat.sub_zero] at h
    omega

/-- Once the differentiated variables are known, the increment at two distinct
coordinates forces precisely the two ordered replacements. -/
lemma split_forces_replacements (ν : ι →₀ ℕ) (i j k c d : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : secondExponent ν i i c d = secondExponent ν i i j k) :
    (c = j ∧ d = k) ∨ (c = k ∧ d = j) := by
  have h₁ := congrArg (fun f : ι →₀ ℕ => f j) he
  have h₂ := congrArg (fun f : ι →₀ ℕ => f k) he
  simp only [secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
    ite_eq_right hij,ite_eq_right hik,ite_eq_right hjk,ite_eq_right hjk.symm,Nat.sub_zero] at h₁ h₂
  by_cases hcj : c = j <;> by_cases hck : c = k <;>
    by_cases hdj : d = j <;> by_cases hdk : d = k
  all_goals simp only [hcj,hck,hdj,hdk,hjk,hjk.symm,ite_true, if_true,ite_false, if_false] at h₁ h₂
  all_goals first | exact Or.inl ⟨hcj,hdk⟩ | exact Or.inr ⟨hck,hdj⟩ | (exfalso; apply hjk; exact hcj.symm.trans hck) | (exfalso; apply hjk; exact hdj.symm.trans hdk) | omega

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

namespace HarmonicCounterexample.Control
open scoped BigOperators
open Matrix MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma linearField_square_second (M : Matrix ι ι 𝕜) (P : MvPolynomial ι 𝕜) :
    linearField M (linearField M P) = linearField (M*M) P+secondField M P := by
  rw [linearField_square]
  congr 1
  simp only [secondField,linearField_apply,Finset.mul_sum,Finset.smul_sum,
    mul_smul_comm,smul_smul,mul_assoc]

omit [DecidableEq ι] in
lemma secondField_monomial (M : Matrix ι ι 𝕜) (ν : ι →₀ ℕ) :
    secondField M (monomial ν 1) =
      ∑ a : ι, ∑ c : ι, ∑ b : ι, ∑ d : ι,
        monomial (secondExponent ν a b c d)
          (M a c*M b d*((ν a:𝕜)*(((ν-single a 1 : ι →₀ ℕ) b):𝕜))) := by
  simp only [secondField,pderiv_monomial,X,monomial_mul_monomial,smul_monomial,
    smul_eq_mul,one_mul,mul_one,secondExponent,mul_assoc]

lemma secondField_coeff (M : Matrix ι ι 𝕜) (ν μ : ι →₀ ℕ) :
    (secondField M (monomial ν 1)).coeff μ =
      ∑ a : ι, ∑ c : ι, ∑ b : ι, ∑ d : ι,
        if secondExponent ν a b c d = μ then
          M a c*M b d*((ν a:𝕜)*(((ν-Finsupp.single a 1 : ι →₀ ℕ) b):𝕜)) else 0 := by
  simp only [secondField_monomial,coeff_sum,coeff_monomial]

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

namespace HarmonicCounterexample.Control
open scoped BigOperators
open Matrix MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma secondExponent_split_iff (ν : ι →₀ ℕ) (i j k a b c d : ι)
    (hn : 2 ≤ ν i) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    secondExponent ν a b c d = secondExponent ν i i j k ↔
      a = i ∧ b = i ∧ ((c = j ∧ d = k) ∨ (c = k ∧ d = j)) := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := split_forces_derivatives ν i j k a b c d hn hij hik h
    subst a; subst b
    exact ⟨rfl,rfl,split_forces_replacements ν i j k c d hij hik hjk h⟩
  · rintro ⟨rfl,rfl,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · rfl
    · simp only [secondExponent,add_comm]

lemma secondField_split_coeff (M : Matrix ι ι 𝕜) (ν : ι →₀ ℕ) (i j k : ι)
    (hn : 2 ≤ ν i) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (secondField M (monomial ν 1)).coeff (secondExponent ν i i j k) =
      2*M i j*M i k*(ν i:𝕜)*((ν i-1:ℕ):𝕜) := by
  rw [secondField_coeff]
  have he (a c b d : ι) :
      (if secondExponent ν a b c d = secondExponent ν i i j k then
        M a c*M b d*((ν a:𝕜)*(((ν-Finsupp.single a 1 : ι →₀ ℕ) b):𝕜)) else 0) =
      (if a = i then if b = i then
        (if c = j then if d = k then M i j*M i k*((ν i:𝕜)*((ν i-1:ℕ):𝕜)) else 0 else 0)+
        (if c = k then if d = j then M i k*M i j*((ν i:𝕜)*((ν i-1:ℕ):𝕜)) else 0 else 0)
       else 0 else 0) := by
    simp only [secondExponent_split_iff ν i j k a b c d hn hij hik hjk]
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b
        by_cases hcj : c = j <;> by_cases hck : c = k <;>
          by_cases hdj : d = j <;> by_cases hdk : d = k
        all_goals simp_all [Finsupp.tsub_apply]
      · simp [hb]
    · simp [ha]
  simp_rw [he]
  simp only [Finset.sum_ite_irrel,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true, if_true,Finset.sum_const_zero]
  ring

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

namespace HarmonicCounterexample.Control
open scoped BigOperators
open Matrix MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma merge_forces_derivatives (ν : ι →₀ ℕ) (i j k a b c d : ι)
    (hj : 1 ≤ ν j) (hk : 1 ≤ ν k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : secondExponent ν a b c d = secondExponent ν j k i i) :
    (a = j ∧ b = k) ∨ (a = k ∧ b = j) := by
  have hj' : a = j ∨ b = j := by
    by_contra! h
    have ht := congrArg (fun f : ι →₀ ℕ => f j) he
    simp only [secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
      ite_eq_right hij,ite_eq_right hjk.symm,ite_eq_right h.1,ite_eq_right h.2,ite_true, if_true,zero_add,Nat.sub_zero] at ht
    omega
  have hk' : a = k ∨ b = k := by
    by_contra! h
    have ht := congrArg (fun f : ι →₀ ℕ => f k) he
    simp only [secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
      ite_eq_right hik,ite_eq_right hjk,ite_eq_right h.1,ite_eq_right h.2,ite_true, if_true,zero_add,Nat.sub_zero] at ht
    omega
  rcases hj' with ha | hb <;> rcases hk' with ha' | hb'
  · exact (hjk (ha.symm.trans ha')).elim
  · exact Or.inl ⟨ha,hb'⟩
  · exact Or.inr ⟨ha',hb⟩
  · exact (hjk (hb.symm.trans hb')).elim

omit [Fintype ι] in
lemma merge_forces_replacements (ν : ι →₀ ℕ) (i j k c d : ι)
    (he : secondExponent ν j k c d = secondExponent ν j k i i) : c = i ∧ d = i := by
  have h : single c 1+single d 1 = (single i 1+single i 1 : ι →₀ ℕ) := add_right_cancel he
  have ht := congrArg (fun f : ι →₀ ℕ => f i) h
  simp only [Finsupp.add_apply,Finsupp.single_apply,ite_true, if_true] at ht
  by_cases hc : c = i <;> by_cases hd : d = i
  · exact ⟨hc,hd⟩
  all_goals simp only [hc,hd,ite_true, if_true,ite_false, if_false] at ht
  all_goals omega

omit [Fintype ι] in
lemma secondExponent_merge_iff (ν : ι →₀ ℕ) (i j k a b c d : ι)
    (hj : 1 ≤ ν j) (hk : 1 ≤ ν k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    secondExponent ν a b c d = secondExponent ν j k i i ↔
      ((a = j ∧ b = k) ∨ (a = k ∧ b = j)) ∧ c = i ∧ d = i := by
  have hs (c d : ι) : secondExponent ν k j c d = secondExponent ν j k c d := by
    simp only [secondExponent,tsub_tsub,add_comm (single k 1) (single j 1)]
  constructor
  · intro h
    have hd := merge_forces_derivatives ν i j k a b c d hj hk hij hik hjk h
    refine ⟨hd,?_⟩
    rcases hd with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · subst a; subst b; exact merge_forces_replacements ν i j k c d h
    · subst a; subst b; exact merge_forces_replacements ν i j k c d (by rwa [hs] at h)
  · rintro ⟨(⟨ha,hb⟩ | ⟨ha,hb⟩),hc,hd⟩
    · subst a; subst b; subst c; subst d; rfl
    · subst a; subst b; subst c; subst d; exact hs _ _

lemma secondField_merge_coeff (M : Matrix ι ι 𝕜) (ν : ι →₀ ℕ) (i j k : ι)
    (hj : 1 ≤ ν j) (hk : 1 ≤ ν k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (secondField M (monomial ν 1)).coeff (secondExponent ν j k i i) =
      2*M j i*M k i*(ν j:𝕜)*(ν k:𝕜) := by
  rw [secondField_coeff]
  have he (a c b d : ι) :
      (if secondExponent ν a b c d = secondExponent ν j k i i then
        M a c*M b d*((ν a:𝕜)*(((ν-Finsupp.single a 1 : ι →₀ ℕ) b):𝕜)) else 0) =
      (if a = j then if b = k then if c = i then if d = i then
        M j i*M k i*((ν j:𝕜)*(ν k:𝕜)) else 0 else 0 else 0 else 0)+
      (if a = k then if b = j then if c = i then if d = i then
        M k i*M j i*((ν k:𝕜)*(ν j:𝕜)) else 0 else 0 else 0 else 0) := by
    simp only [secondExponent_merge_iff ν i j k a b c d hj hk hij hik hjk]
    by_cases hc : c = i <;> by_cases hd : d = i
    all_goals simp only [hc,hd,and_true,and_false,↓reduceIte]
    all_goals try simp
    by_cases haj : a = j <;> by_cases hak : a = k <;>
      by_cases hbj : b = j <;> by_cases hbk : b = k
    all_goals simp_all
  simp_rw [he]
  simp only [Finset.sum_ite_irrel,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true, if_true,Finset.sum_const_zero]
  ring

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

namespace HarmonicCounterexample.Control
open scoped BigOperators
open MvPolynomial Finsupp
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma split_exponent_ne (ν : ι →₀ ℕ) (i j k : ι)
    (hn : 2 ≤ ν i) (hij : i ≠ j) (hik : i ≠ k) :
    secondExponent ν i i j k ≠ ν := by
  intro h
  have ht := congrArg (fun f : ι →₀ ℕ => f i) h
  simp only [secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
    ite_eq_right hij.symm,ite_eq_right hik.symm,ite_true, if_true,zero_add] at ht
  omega

omit [Fintype ι] in
lemma merge_exponent_ne (ν : ι →₀ ℕ) (i j k : ι)
    (hj : 1 ≤ ν j) (hij : i ≠ j) (hjk : j ≠ k) :
    secondExponent ν j k i i ≠ ν := by
  intro h
  have ht := congrArg (fun f : ι →₀ ℕ => f j) h
  simp only [secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
    ite_eq_right hij,ite_eq_right hjk.symm,ite_true, if_true,zero_add,Nat.sub_zero] at ht
  omega

lemma fieldSquare_split_coeff (M : Matrix ι ι 𝕜) (hM : M*M = -1)
    {l : ℕ} (ν : ι →₀ ℕ) (hν : (monomial ν (1:𝕜)).IsHomogeneous l) (i j k : ι)
    (hn : 2 ≤ ν i) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (linearField M (linearField M (monomial ν 1))).coeff (secondExponent ν i i j k) =
      2*M i j*M i k*(ν i:𝕜)*((ν i-1:ℕ):𝕜) := by
  rw [linearField_square_second,hM,linearField_neg_one _ hν,
    MvPolynomial.coeff_add,coeff_smul,
    coeff_monomial,ite_eq_right (split_exponent_ne ν i j k hn hij hik).symm]
  simp only [smul_zero,zero_add,secondField_split_coeff M ν i j k hn hij hik hjk]

lemma fieldSquare_merge_coeff (M : Matrix ι ι 𝕜) (hM : M*M = -1)
    {l : ℕ} (ν : ι →₀ ℕ) (hν : (monomial ν (1:𝕜)).IsHomogeneous l) (i j k : ι)
    (hj : 1 ≤ ν j) (hk : 1 ≤ ν k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (linearField M (linearField M (monomial ν 1))).coeff (secondExponent ν j k i i) =
      2*M j i*M k i*(ν j:𝕜)*(ν k:𝕜) := by
  rw [linearField_square_second,hM,linearField_neg_one _ hν,
    MvPolynomial.coeff_add,coeff_smul,
    coeff_monomial,ite_eq_right (merge_exponent_ne ν i j k hj hij hjk).symm]
  simp only [smul_zero,zero_add,secondField_merge_coeff M ν i j k hj hk hij hik hjk]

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

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
variable {s l : ℕ}

lemma signedIndex_ne {i j : Fin s} (h : i ≠ j) (ε β : Bool) :
    signedIndex i ε ≠ signedIndex j β := by
  cases ε <;> cases β <;> simp [signedIndex,h]

lemma coordinateSign_ne_zero (a : Fin s ⊕ Fin s) : coordinateSign a ≠ 0 := by
  rcases a with i | i <;> simp [coordinateSign]

lemma traceFree_offdiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {i j : ι} (h : i ≠ j) : traceFree A i j = A i j := by
  simp [traceFree,h]

lemma angularSquare_entry (J : ComplexStructure (Fin s ⊕ Fin s))
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l) :
    (angularRepresentation l J.matrix*angularRepresentation l J.matrix) μ ν =
      (linearField (splitMatrix J) (linearField (splitMatrix J) (monomial ν.1 1))).coeff μ.1 := by
  change (homogeneousMatrix l (splitFieldMatrix J.matrix)*
    homogeneousMatrix l (splitFieldMatrix J.matrix)) μ ν = _
  rw [splitFieldMatrix_complex,homogeneousMatrix_square_apply]

/-- The manuscript's actual split coefficient. Its nonvanishing is not an
assumption about a spectral surrogate. -/
lemma angularSquare_split_coefficient (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hn : 2 ≤ ν.1 (signedIndex i ε))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex i ε) (signedIndex i ε)
      (signedIndex j β) (signedIndex k γ)) :
    traceFree (angularRepresentation l (triple i j k).matrix*
      angularRepresentation l (triple i j k).matrix) μ ν =
      Complex.I*coordinateSign (signedIndex i ε)/2*
        (ν.1 (signedIndex i ε):ℂ)*((ν.1 (signedIndex i ε)-1:ℕ):ℂ) := by
  have hi := signedIndex_ne hij ε β
  have hk := signedIndex_ne hik ε γ
  have hj := signedIndex_ne hjk β γ
  have hne : μ ≠ ν := by
    intro h
    have he := congrArg Subtype.val h
    rw [hμ] at he
    exact split_exponent_ne ν.1 _ _ _ hn hi hk he
  rw [traceFree_offdiagonal _ hne,angularSquare_entry,hμ,
    fieldSquare_split_coeff _ (splitMatrix_square _) ν.1
      (isHomogeneous_monomial (1:ℂ) ν.2) _ _ _ hn hi hk hj,
    triple_split_ij i j k hij hik hjk ε β,triple_split_ik i j k hij hik hjk ε γ]
  ring

lemma angularSquare_split_nonzero (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hn : 2 ≤ ν.1 (signedIndex i ε))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex i ε) (signedIndex i ε)
      (signedIndex j β) (signedIndex k γ)) :
    traceFree (angularRepresentation l (triple i j k).matrix*
      angularRepresentation l (triple i j k).matrix) μ ν ≠ 0 := by
  rw [angularSquare_split_coefficient i j k hij hik hjk ε β γ μ ν hn hμ]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero
    (mul_ne_zero Complex.I_ne_zero (coordinateSign_ne_zero _)) (by norm_num))
      (Nat.cast_ne_zero.2 (by omega))) (Nat.cast_ne_zero.2 (by omega))

lemma angularSquare_merge_coefficient (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hnj : 1 ≤ ν.1 (signedIndex j β)) (hnk : 1 ≤ ν.1 (signedIndex k γ))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex j β) (signedIndex k γ)
      (signedIndex i ε) (signedIndex i ε)) :
    traceFree (angularRepresentation l (triple i j k).matrix*
      angularRepresentation l (triple i j k).matrix) μ ν =
      -Complex.I*coordinateSign (signedIndex i ε)/2*
        (ν.1 (signedIndex j β):ℂ)*(ν.1 (signedIndex k γ):ℂ) := by
  have hi := signedIndex_ne hij ε β
  have hk := signedIndex_ne hik ε γ
  have hj := signedIndex_ne hjk β γ
  have hne : μ ≠ ν := by
    intro h
    have he := congrArg Subtype.val h
    rw [hμ] at he
    exact merge_exponent_ne ν.1 _ _ _ hnj hi hj he
  rw [traceFree_offdiagonal _ hne,angularSquare_entry,hμ,
    fieldSquare_merge_coeff _ (splitMatrix_square _) ν.1
      (isHomogeneous_monomial (1:ℂ) ν.2) _ _ _ hnj hnk hi hk hj,
    triple_split_ji i j k hij hik hjk ε β,triple_split_ki i j k hij hik hjk ε γ]
  ring

lemma angularSquare_merge_nonzero (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hnj : 1 ≤ ν.1 (signedIndex j β)) (hnk : 1 ≤ ν.1 (signedIndex k γ))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex j β) (signedIndex k γ)
      (signedIndex i ε) (signedIndex i ε)) :
    traceFree (angularRepresentation l (triple i j k).matrix*
      angularRepresentation l (triple i j k).matrix) μ ν ≠ 0 := by
  rw [angularSquare_merge_coefficient i j k hij hik hjk ε β γ μ ν hnj hnk hμ]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero
    (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (coordinateSign_ne_zero _)) (by norm_num))
      (Nat.cast_ne_zero.2 (by omega))) (Nat.cast_ne_zero.2 (by omega))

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

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
variable {s l : ℕ}

lemma monomialWeight_eq_int {μ ν : Fin s ⊕ Fin s →₀ ℕ} {a : Fin s}
    (h : monomialWeight μ a = monomialWeight ν a) :
    (μ (.inl a):ℤ)-μ (.inr a) = (ν (.inl a):ℤ)-ν (.inr a) := by
  unfold monomialWeight at h
  exact_mod_cast h

lemma split_three_weight_shifts (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hn : 2 ≤ ν.1 (signedIndex i ε))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex i ε) (signedIndex i ε)
      (signedIndex j β) (signedIndex k γ)) :
    (monomialWeight μ.1 i-monomialWeight ν.1 i ≠ 0) ∧
    (monomialWeight μ.1 j-monomialWeight ν.1 j ≠ 0) ∧
    (monomialWeight μ.1 k-monomialWeight ν.1 k ≠ 0) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro h
    have ht := monomialWeight_eq_int (sub_eq_zero.1 h)
    rw [hμ] at ht
    cases ε <;> cases β <;> cases γ
    all_goals
      simp only [signedIndex,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,
        secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
        hij,hik,hjk,hij.symm,hik.symm,hjk.symm,ite_false,ite_true,
        zero_add,add_zero,Nat.sub_zero] at ht hn
      omega

lemma merge_three_weight_shifts (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hnj : 1 ≤ ν.1 (signedIndex j β)) (hnk : 1 ≤ ν.1 (signedIndex k γ))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex j β) (signedIndex k γ)
      (signedIndex i ε) (signedIndex i ε)) :
    (monomialWeight μ.1 i-monomialWeight ν.1 i ≠ 0) ∧
    (monomialWeight μ.1 j-monomialWeight ν.1 j ≠ 0) ∧
    (monomialWeight μ.1 k-monomialWeight ν.1 k ≠ 0) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro h
    have ht := monomialWeight_eq_int (sub_eq_zero.1 h)
    rw [hμ] at ht
    cases ε <;> cases β <;> cases γ
    all_goals
      simp only [signedIndex,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,
        secondExponent,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
        hij,hik,hjk,hij.symm,hik.symm,hjk.symm,ite_false,ite_true,
        zero_add,add_zero,Nat.sub_zero] at ht hnj hnk
      omega

/-- Both directions of each legal token split are genuinely generated by squared
orthogonal complex structures. Endpoints are actual homogeneous monomials. -/
theorem angularLie_legal_split (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hexμ : ExtremeMonomial μ) (hexν : ExtremeMonomial ν)
    (hn : 2 ≤ ν.1 (signedIndex i ε))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex i ε) (signedIndex i ε)
      (signedIndex j β) (signedIndex k γ)) :
    single μ ν (1:ℂ) ∈ angularLie l := by
  obtain ⟨ha,hb,hc⟩ := split_three_weight_shifts i j k hij hik hjk ε β γ μ ν hn hμ
  exact angularLie_extreme_entry _ (angularLie_generator l (triple i j k)) μ ν hexμ hexν
    i j k hij hik hjk ha hb hc
    (angularSquare_split_nonzero i j k hij hik hjk ε β γ μ ν hn hμ)

theorem angularLie_legal_merge (i j k : Fin s)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ε β γ : Bool)
    (μ ν : MonomialIndex (Fin s ⊕ Fin s) l)
    (hexμ : ExtremeMonomial μ) (hexν : ExtremeMonomial ν)
    (hnj : 1 ≤ ν.1 (signedIndex j β)) (hnk : 1 ≤ ν.1 (signedIndex k γ))
    (hμ : μ.1 = secondExponent ν.1 (signedIndex j β) (signedIndex k γ)
      (signedIndex i ε) (signedIndex i ε)) :
    single μ ν (1:ℂ) ∈ angularLie l := by
  obtain ⟨ha,hb,hc⟩ := merge_three_weight_shifts i j k hij hik hjk ε β γ μ ν hnj hnk hμ
  exact angularLie_extreme_entry _ (angularLie_generator l (triple i j k)) μ ν hexμ hexν
    i j k hij hik hjk ha hb hc
    (angularSquare_merge_nonzero i j k hij hik hjk ε β γ μ ν hnj hnk hμ)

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

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

lemma branchMonomial_extreme (ε : Bool) (h r t : ℕ) (ht : t ≤ h) :
    ExtremeMonomial (branchMonomial ε h r t ht) := by
  intro a
  cases ε
  · by_cases ha : a = 0
    · left
      subst a
      first | (simp [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; all_goals first | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | rfl | decide) | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]
    · right
      simp [branchMonomial,branchExponent,signedIndex,ha,eq_comm]
  · right
    simp [branchMonomial,branchExponent,signedIndex]

lemma branchMonomial_coordinate (ε : Bool) (h r t : ℕ) (ht : t ≤ h) :
    (branchMonomial ε h r t ht).1 (.inl 1) = t := by
  cases ε <;> (first | (simp [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; all_goals first | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | rfl | decide) | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl])

lemma branchMonomial_distinct (ε : Bool) (h r a b : ℕ) (ha : a ≤ h) (hb : b ≤ h)
    (hab : a ≠ b) : branchMonomial ε h r a ha ≠ branchMonomial ε h r b hb := by
  intro he
  have hh := congrArg (fun p : MonomialIndex (Fin 8 ⊕ Fin 8) (2*h+r) => p.1 (.inl 1)) he
  rw [branchMonomial_coordinate,branchMonomial_coordinate] at hh
  exact hab hh

lemma branchMonomial_pair_count (ε : Bool) (h r t : ℕ) (ht : t < h) :
    2 ≤ (branchMonomial ε h r t (Nat.le_of_lt ht)).1 (signedIndex 0 ε) := by
  cases ε <;> norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]
  all_goals omega

lemma branchMonomial_split (ε : Bool) (h r t : ℕ) (ht : t < h) :
    (branchMonomial ε h r (t+1) ht).1 =
      secondExponent (branchMonomial ε h r t (Nat.le_of_lt ht)).1
        (signedIndex 0 ε) (signedIndex 0 ε) (.inl 1) (.inl 2) := by
  ext a
  rcases a with a | a
  all_goals
    cases ε <;> by_cases ha : a = 0 <;> by_cases hb : a = 1 <;> by_cases hc : a = 2
    all_goals
      simp_all only [branchMonomial,branchExponent,secondExponent,signedIndex,
        Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Finsupp.add_apply,Finsupp.tsub_apply,
        Finsupp.single_apply,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
        eq_comm,ite_false,ite_true,zero_add,add_zero,Nat.sub_zero] <;> omega

lemma branchMonomial_merge (ε : Bool) (h r t : ℕ) (ht : t < h) :
    (branchMonomial ε h r t (Nat.le_of_lt ht)).1 =
      secondExponent (branchMonomial ε h r (t+1) ht).1
        (.inl 1) (.inl 2) (signedIndex 0 ε) (signedIndex 0 ε) := by
  ext a
  rcases a with a | a
  all_goals
    cases ε <;> by_cases ha : a = 0 <;> by_cases hb : a = 1 <;> by_cases hc : a = 2
    all_goals
      simp_all only [branchMonomial,branchExponent,secondExponent,signedIndex,
        Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Finsupp.add_apply,Finsupp.tsub_apply,
        Finsupp.single_apply,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
        eq_comm,ite_false,ite_true,zero_add,add_zero,Nat.sub_zero] <;> omega

lemma angularLie_branch_edges (ε : Bool) (h r t : ℕ) (ht : t < h) :
    single (branchMonomial ε h r (t+1) ht) (branchMonomial ε h r t (Nat.le_of_lt ht)) (1:ℂ)
      ∈ angularLie (2*h+r) ∧
    single (branchMonomial ε h r t (Nat.le_of_lt ht)) (branchMonomial ε h r (t+1) ht) (1:ℂ)
      ∈ angularLie (2*h+r) := by
  constructor
  · exact angularLie_legal_split 0 1 2 (by decide) (by decide) (by decide) ε true true
      _ _ (branchMonomial_extreme ε h r (t+1) ht) (branchMonomial_extreme ε h r t (Nat.le_of_lt ht))
      (branchMonomial_pair_count ε h r t ht) (branchMonomial_split ε h r t ht)
  · apply angularLie_legal_merge 0 1 2 (by decide) (by decide) (by decide) ε true true
      _ _ (branchMonomial_extreme ε h r t (Nat.le_of_lt ht)) (branchMonomial_extreme ε h r (t+1) ht)
    · rw [show signedIndex (1:Fin 8) true = .inl 1 by rfl,branchMonomial_coordinate]
      omega
    · change 1 ≤ (branchMonomial ε h r (t+1) ht).1 (.inl 2)
      cases ε <;> (first | (simp [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; all_goals first | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | rfl | decide) | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl])
    · exact branchMonomial_merge ε h r t ht

lemma angularLie_branch_endpoints (ε : Bool) (h r t : ℕ) (ht : t ≤ h) (hp : 0 < t) :
    single (branchMonomial ε h r t ht) (branchMonomial ε h r 0 (Nat.zero_le h)) (1:ℂ)
      ∈ angularLie (2*h+r) ∧
    single (branchMonomial ε h r 0 (Nat.zero_le h)) (branchMonomial ε h r t ht) (1:ℂ)
      ∈ angularLie (2*h+r) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have he := angularLie_branch_edges ε h r t ht
    by_cases hz : t = 0
    · subst t; exact he
    · have hi := ih (by omega) (by omega)
      have hn := branchMonomial_distinct ε h r (t+1) 0 ht (Nat.zero_le h) (by omega)
      constructor
      · have hb := (angularLie (2*h+r)).lie_mem he.1 hi.1
        rw [bracket_units _ _ _ hn.symm] at hb
        exact hb
      · have hb := (angularLie (2*h+r)).lie_mem hi.2 he.2
        rw [bracket_units _ _ _ hn] at hb
        exact hb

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

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing

lemma pureMonomial_ne {l : ℕ} (hl : 0 < l) : pureMonomial false l ≠ pureMonomial true l := by
  intro h
  have he := congrArg (fun p : MonomialIndex (Fin 8 ⊕ Fin 8) l => p.1 (.inl 0)) h
  norm_num [pureMonomial,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl] at he
  omega

lemma branchMonomial_start (ε : Bool) (h r : ℕ) :
    branchMonomial ε h r 0 (Nat.zero_le h) = pureMonomial ε (2*h+r) := by
  apply Subtype.ext
  simp [branchMonomial,branchExponent,pureMonomial]

lemma evenBranch_common (h : ℕ) :
    branchMonomial false h 0 h le_rfl = branchMonomial true h 0 h le_rfl := by
  apply Subtype.ext
  simp [branchMonomial,branchExponent]

lemma angularLie_even_endpoint (h : ℕ) (hh : 0 < h) :
    single (pureMonomial true (2*h)) (pureMonomial false (2*h)) (1:ℂ) ∈ angularLie (2*h) := by
  have hm := angularLie_branch_endpoints false h 0 h le_rfl hh
  have hp := angularLie_branch_endpoints true h 0 h le_rfl hh
  rw [evenBranch_common] at hm
  have hb := (angularLie (2*h+0)).lie_mem hp.2 hm.1
  rw [branchMonomial_start,branchMonomial_start] at hb
  rw [bracket_units _ _ _ (pureMonomial_ne (by omega))] at hb
  simpa only [Nat.add_zero] using hb

lemma oddEndpoint_extreme (h : ℕ) (hh : 0 < h) : ExtremeMonomial (oddEndpoint h hh) := by
  intro a
  right
  simp [oddEndpoint]

lemma oddEndpoint_ne_pure (ε : Bool) (h : ℕ) (hh : 0 < h) :
    oddEndpoint h hh ≠ pureMonomial ε (2*h+1) := by
  intro he
  have ht := congrArg (fun p : MonomialIndex (Fin 8 ⊕ Fin 8) (2*h+1) => p.1 (.inl 2)) he
  cases ε <;> norm_num [oddEndpoint,pureMonomial,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl] at ht
  all_goals omega

lemma oddEndpoint_merge (ε : Bool) (h : ℕ) (hh : 0 < h) :
    (oddEndpoint h hh).1 = secondExponent (branchMonomial ε h 1 h le_rfl).1
      (signedIndex 0 ε) (.inl 1) (.inl 3) (.inl 3) := by
  ext a
  rcases a with a | a
  all_goals
    cases ε <;> by_cases ha : a = 0 <;> by_cases hb : a = 1 <;>
      by_cases hc : a = 2 <;> by_cases hd : a = 3
    all_goals
      simp_all only [oddEndpoint,branchMonomial,branchExponent,secondExponent,signedIndex,
        Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Finsupp.add_apply,Finsupp.tsub_apply,
        Finsupp.single_apply,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
        eq_comm,ite_false,ite_true,zero_add,add_zero,Nat.sub_zero,Nat.sub_self,mul_zero] <;> omega

lemma oddEndpoint_split (ε : Bool) (h : ℕ) (hh : 0 < h) :
    (branchMonomial ε h 1 h le_rfl).1 = secondExponent (oddEndpoint h hh).1
      (.inl 3) (.inl 3) (signedIndex 0 ε) (.inl 1) := by
  ext a
  rcases a with a | a
  all_goals
    cases ε <;> by_cases ha : a = 0 <;> by_cases hb : a = 1 <;>
      by_cases hc : a = 2 <;> by_cases hd : a = 3
    all_goals
      simp_all only [oddEndpoint,branchMonomial,branchExponent,secondExponent,signedIndex,
        Bool.false_eq_true,ite_false, if_false,ite_true, if_true,Finsupp.add_apply,Finsupp.tsub_apply,
        Finsupp.single_apply,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
        eq_comm,ite_false,ite_true,zero_add,add_zero,Nat.sub_zero,Nat.sub_self,mul_zero] <;> omega

lemma angularLie_odd_last_edges (ε : Bool) (h : ℕ) (hh : 0 < h) :
    single (oddEndpoint h hh) (branchMonomial ε h 1 h le_rfl) (1:ℂ) ∈ angularLie (2*h+1) ∧
    single (branchMonomial ε h 1 h le_rfl) (oddEndpoint h hh) (1:ℂ) ∈ angularLie (2*h+1) := by
  constructor
  · apply angularLie_legal_merge 3 0 1 (by decide) (by decide) (by decide) true ε true
      _ _ (oddEndpoint_extreme h hh) (branchMonomial_extreme ε h 1 h le_rfl)
    · cases ε <;> (first | (simp [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; all_goals first | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | rfl | decide) | (norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | norm_num [branchMonomial,branchExponent,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl])
    · rw [show signedIndex (1:Fin 8) true = .inl 1 by rfl,branchMonomial_coordinate]
      exact hh
    · exact oddEndpoint_merge ε h hh
  · apply angularLie_legal_split 3 0 1 (by decide) (by decide) (by decide) true ε true
      _ _ (branchMonomial_extreme ε h 1 h le_rfl) (oddEndpoint_extreme h hh)
    · first | (simp [oddEndpoint,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; all_goals first | (norm_num [oddEndpoint,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | rfl | decide) | (norm_num [oddEndpoint,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]; done) | norm_num [oddEndpoint,signedIndex,Finsupp.single_apply,Fin.ext_iff,Sum.inr_ne_inl]
    · exact oddEndpoint_split ε h hh

lemma angularLie_odd_branch_endpoints (ε : Bool) (h : ℕ) (hh : 0 < h) :
    single (oddEndpoint h hh) (pureMonomial ε (2*h+1)) (1:ℂ) ∈ angularLie (2*h+1) ∧
    single (pureMonomial ε (2*h+1)) (oddEndpoint h hh) (1:ℂ) ∈ angularLie (2*h+1) := by
  have hb := angularLie_branch_endpoints ε h 1 h le_rfl hh
  rw [branchMonomial_start] at hb
  have he := angularLie_odd_last_edges ε h hh
  constructor
  · have hc := (angularLie (2*h+1)).lie_mem he.1 hb.1
    rw [bracket_units _ _ _ (oddEndpoint_ne_pure ε h hh).symm] at hc
    exact hc
  · have hc := (angularLie (2*h+1)).lie_mem hb.2 he.2
    rw [bracket_units _ _ _ (oddEndpoint_ne_pure ε h hh)] at hc
    exact hc

lemma angularLie_odd_endpoint (h : ℕ) (hh : 0 < h) :
    single (pureMonomial true (2*h+1)) (pureMonomial false (2*h+1)) (1:ℂ) ∈ angularLie (2*h+1) := by
  have hm := angularLie_odd_branch_endpoints false h hh
  have hp := angularLie_odd_branch_endpoints true h hh
  have hb := (angularLie (2*h+1)).lie_mem hp.2 hm.1
  rw [bracket_units _ _ _ (pureMonomial_ne (by omega))] at hb
  exact hb

/-- A genuine rank-one endpoint unit on every degree needed in the n=16
construction. This is produced, not hypothesized. -/
theorem angularLie_endpoint (l : ℕ) (hl : 2 ≤ l) :
    single (pureMonomial true l) (pureMonomial false l) (1:ℂ) ∈ angularLie l := by
  rcases Nat.mod_two_eq_zero_or_one l with he | ho
  · have hl' : l = 2*(l/2) := by omega
    rw [hl']
    exact angularLie_even_endpoint (l/2) (by omega)
  · have hl' : l = 2*(l/2)+1 := by omega
    rw [hl']
    exact angularLie_odd_endpoint (l/2) (by omega)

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

namespace HarmonicCounterexample.Control
open MvPolynomial Matrix
open scoped BigOperators
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma homogeneousChange_apply_val (l : ℕ) (M : Matrix ι ι 𝕜)
    (P : homogeneousSubmodule ι 𝕜 l) :
    (homogeneousChange l M P).1 = linearChange M P.1 := rfl

lemma homogeneousChange_one (l : ℕ) : homogeneousChange l (1 : Matrix ι ι 𝕜) = 1 := by
  ext P : 1
  apply Subtype.ext
  change linearChange 1 P.1 = P.1
  rw [linearChange_one]
  rfl

omit [DecidableEq ι] in
lemma homogeneousChange_mul (l : ℕ) (M N : Matrix ι ι 𝕜) :
    homogeneousChange l M*homogeneousChange l N = homogeneousChange l (N*M) := by
  ext P : 1
  apply Subtype.ext
  exact AlgHom.congr_fun (linearChange_comp M N) P.1

lemma homogeneousChange_field (l : ℕ) (M N K : Matrix ι ι 𝕜) (h : N*M=M*K) :
    homogeneousChange l M*homogeneousField l N = homogeneousField l K*homogeneousChange l M := by
  ext P : 1
  apply Subtype.ext
  exact linearChange_linearField M N K h P.1

lemma homogeneousChangeMatrix_one (l : ℕ) : homogeneousChangeMatrix l (1 : Matrix ι ι 𝕜) = 1 := by
  unfold homogeneousChangeMatrix
  rw [homogeneousChange_one,map_one]

lemma homogeneousChangeMatrix_mul (l : ℕ) (M N : Matrix ι ι 𝕜) :
    homogeneousChangeMatrix l M*homogeneousChangeMatrix l N = homogeneousChangeMatrix l (N*M) := by
  unfold homogeneousChangeMatrix
  rw [← map_mul,homogeneousChange_mul]

lemma homogeneousChangeMatrix_field (l : ℕ) (M N K : Matrix ι ι 𝕜) (h : N*M=M*K) :
    homogeneousChangeMatrix l M*homogeneousMatrix l N = homogeneousMatrix l K*homogeneousChangeMatrix l M := by
  change (LinearMap.toMatrixAlgEquiv (homogeneousBasis l) (homogeneousChange l M))*
      (LinearMap.toMatrixAlgEquiv (homogeneousBasis l) (homogeneousField l N)) =
    (LinearMap.toMatrixAlgEquiv (homogeneousBasis l) (homogeneousField l K))*
      (LinearMap.toMatrixAlgEquiv (homogeneousBasis l) (homogeneousChange l M))
  rw [← map_mul,← map_mul,homogeneousChange_field l M N K h]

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

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma splitFieldMatrix_one (s : ℕ) : splitFieldMatrix (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) = 1 := by
  change splitChange s * _ * unsplitChange s = 1
  have h : (1 : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ).map Complex.ofReal = 1 := by
    exact Complex.ofRealHom.mapMatrix.map_one
  rw [h,mul_one,split_unsplit]

end HarmonicCounterexample.Berger.ComplexStructure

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

namespace HarmonicCounterexample.Control
open Matrix MvPolynomial HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma matrix_conjugate_traceFree (G H A : Matrix ι ι 𝕜) (hGH : G*H = 1) (hHG : H*G = 1) :
    G*traceFree A*H = traceFree (G*A*H) := by
  have ht : (G*A*H).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, hHG,one_mul]
  simp only [traceFree,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,hGH,ht]

lemma matrix_conjugate_lie (G H A B : Matrix ι ι 𝕜) (hHG : H*G = 1) :
    G*⁅A,B⁆*H = ⁅G*A*H,G*B*H⁆ := by
  change G*(A*B-B*A)*H = (G*A*H)*(G*B*H)-(G*B*H)*(G*A*H)
  simp only [mul_sub,sub_mul,mul_assoc,← mul_assoc H G,hHG,one_mul]

/-- Conjugation closure follows from closure of the actual generators. -/
lemma conjugation_lieSpan (T : Set (Matrix ι ι 𝕜)) (G H : Matrix ι ι 𝕜) (hHG : H*G = 1)
    (hT : ∀ A ∈ T,G*A*H ∈ LieSubalgebra.lieSpan 𝕜 _ T) :
    ∀ A ∈ LieSubalgebra.lieSpan 𝕜 _ T,G*A*H ∈ LieSubalgebra.lieSpan 𝕜 _ T := by
  intro A hA
  induction hA using LieSubalgebra.lieSpan_induction with
  | mem A hA => exact hT A hA
  | zero => simpa only [mul_zero,zero_mul] using (LieSubalgebra.lieSpan 𝕜 _ T).zero_mem
  | add A B hA hB ihA ihB =>
    simpa only [mul_add,add_mul] using (LieSubalgebra.lieSpan 𝕜 _ T).add_mem ihA ihB
  | smul c A hA ih =>
    simpa only [mul_smul_comm,smul_mul_assoc] using (LieSubalgebra.lieSpan 𝕜 _ T).smul_mem c ih
  | lie A B hA hB ihA ihB =>
    rw [matrix_conjugate_lie G H A B hHG]
    exact (LieSubalgebra.lieSpan 𝕜 _ T).lie_mem ihA ihB

variable {s : ℕ}

lemma angularChange_orthogonal (l : ℕ) (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (hR : Rᵀ*R = 1) : angularChange l R*angularChange l Rᵀ = 1 := by
  unfold angularChange
  rw [homogeneousChangeMatrix_mul,← splitFieldMatrix_mul,hR,splitFieldMatrix_one,homogeneousChangeMatrix_one]

lemma angularChange_field (l : ℕ) (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (hR : Rᵀ*R = 1) (J : ComplexStructure (Fin s ⊕ Fin s)) :
    angularChange l R*angularRepresentation l J.matrix*angularChange l Rᵀ =
      angularRepresentation l (J.orthogonalConjugate R hR).matrix := by
  have hRR : R*Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hi : splitFieldMatrix J.matrix*splitFieldMatrix R =
      splitFieldMatrix R*splitFieldMatrix (J.orthogonalConjugate R hR).matrix := by
    rw [← splitFieldMatrix_mul,← splitFieldMatrix_mul]
    congr 1
    change J.matrix*R = R*(Rᵀ*J.matrix*R)
    simp only [← mul_assoc,hRR,one_mul]
  change homogeneousChangeMatrix l (splitFieldMatrix R)*homogeneousMatrix l (splitFieldMatrix J.matrix)*
    angularChange l Rᵀ = homogeneousMatrix l (splitFieldMatrix (J.orthogonalConjugate R hR).matrix)
  rw [homogeneousChangeMatrix_field l _ _ _ hi,mul_assoc]
  change _*(angularChange l R*angularChange l Rᵀ) = _
  rw [angularChange_orthogonal l R hR,mul_one]

lemma angularLie_orthogonal_conjugate (l : ℕ) (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (hR : Rᵀ*R = 1) : ∀ A ∈ angularLie l,
    angularChange l R*A*angularChange l Rᵀ ∈ angularLie l := by
  have hRR : R*Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hG := angularChange_orthogonal l R hR
  have hH : angularChange l Rᵀ*angularChange l R = 1 := by
    simpa only [transpose_transpose] using angularChange_orthogonal l Rᵀ (by simpa using hRR)
  apply conjugation_lieSpan _ _ _ hH
  rintro _ ⟨J,rfl⟩
  rw [matrix_conjugate_traceFree _ _ _ hG hH]
  have he : angularChange l R*(angularRepresentation l J.matrix*angularRepresentation l J.matrix)*angularChange l Rᵀ =
      angularRepresentation l (J.orthogonalConjugate R hR).matrix*
      angularRepresentation l (J.orthogonalConjugate R hR).matrix := by
    rw [← angularChange_field l R hR J]
    simp only [mul_assoc,← mul_assoc (angularChange l Rᵀ) (angularChange l R),hH,one_mul]
  rw [he]
  exact angularLie_generator l (J.orthogonalConjugate R hR)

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

namespace HarmonicCounterexample.Control
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension of an actual ordered real orthonormal two-frame to an orthogonal
coordinate matrix. Both orientation classes are intentionally allowed. -/
lemma orthogonalMatrix_two_rows (i j : ι) (hij : i ≠ j)
    (u v : EuclideanSpace ℝ ι)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    ∃ R : Matrix ι ι ℝ,Rᵀ*R = 1 ∧ (∀ a,R i a = u a) ∧ (∀ a,R j a = v a) := by
  let f : ι → EuclideanSpace ℝ ι := fun a => if a=i then u else if a=j then v else 0
  have hf : Orthonormal ℝ (({i,j}:Set ι).domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1=i ∨ a.1=j := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using a.2
    have hb : b.1=i ∨ b.1=j := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using b.2
    rcases ha with ha | ha <;> rcases hb with hb | hb
    all_goals
      have ha' : (a=b) ↔ (a.1=b.1) := Subtype.ext_iff
      simp only [ha',Set.domRestrict_apply,f,ha,hb,ite_eq_right hij,ite_eq_right hij.symm]
      first | exact hu | exact hv | exact huv | exact (real_inner_comm u v).trans huv
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let R : Matrix ι ι ℝ := fun a c => b a c
  have hr : R*Rᵀ = 1 := by
    ext a c
    have he := (orthonormal_iff_ite.1 b.orthonormal) a c
    change (∑ x : ι,b a x*b c x) = if a=c then 1 else 0
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,mul_comm] using he
  refine ⟨R,mul_eq_one_comm.1 hr,?_,?_⟩
  · intro a
    have h := hb i (by simp)
    simp only [f,ite_true, if_true] at h
    exact congrArg (fun x : EuclideanSpace ℝ ι => x a) h
  · intro a
    have h := hb j (by simp)
    simp only [f,Ne.symm hij,ite_false, if_false,ite_true, if_true] at h
    exact congrArg (fun x : EuclideanSpace ℝ ι => x a) h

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

namespace HarmonicCounterexample.Control
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma complex_null_parts (z : ι → ℂ) (hz : ∑ a : ι,z a*z a = 0) :
    (∑ a : ι,(z a).re*(z a).re) = ∑ a : ι,(z a).im*(z a).im ∧
    (∑ a : ι,(z a).re*(z a).im) = 0 := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.re_sum,Complex.mul_re,Complex.zero_re,Finset.sum_sub_distrib] at hr
  simp only [Complex.im_sum,Complex.mul_im,Complex.zero_im] at hi
  have he : (∑ a : ι,((z a).re*(z a).im+(z a).im*(z a).re)) =
      2*∑ a : ι,(z a).re*(z a).im := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he] at hi
  exact ⟨sub_eq_zero.1 hr,by linarith⟩

/-- Every nonzero complex-null vector really is a scalar multiple of an
orthogonal real two-frame; this is not an orbit-transitivity assumption. -/
lemma nullVector_orthogonal_frame (i j : ι) (hij : i ≠ j)
    (z : ι → ℂ) (hz : ∑ a : ι,z a*z a = 0) (hn : z ≠ 0) :
    ∃ (r : ℝ) (R : Matrix ι ι ℝ),0 < r ∧ Rᵀ*R = 1 ∧
      ∀ a,z a = (r:ℂ)*((R i a:ℂ)+Complex.I*(R j a:ℂ)) := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun a => (z a).re)
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun a => (z a).im)
  have hp := complex_null_parts z hz
  have heq : inner ℝ u u = inner ℝ v v := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,u,v,
      PiLp.toLp_apply] using hp.1
  have huv : inner ℝ u v = 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,u,v,
      PiLp.toLp_apply,mul_comm] using hp.2
  have hu : u ≠ 0 := by
    intro h
    have hv : v = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).1
      rw [← heq,h,inner_zero_left]
    apply hn
    funext a
    apply Complex.ext
    · have hh := congrArg (fun x : EuclideanSpace ℝ ι => x a) h
      exact hh
    · have hh := congrArg (fun x : EuclideanSpace ℝ ι => x a) hv
      exact hh
  let r := ‖u‖
  have hr : 0 < r := norm_pos_iff.2 hu
  have hr0 : r ≠ 0 := ne_of_gt hr
  have huu : inner ℝ u u = r^2 := real_inner_self_eq_norm_sq u
  have hvv : inner ℝ v v = r^2 := heq.symm.trans huu
  have hun : inner ℝ (r⁻¹ • u) (r⁻¹ • u) = 1 := by
    simp only [real_inner_smul_left,inner_smul_right,huu]
    field_simp
  have hvn : inner ℝ (r⁻¹ • v) (r⁻¹ • v) = 1 := by
    simp only [real_inner_smul_left,inner_smul_right,hvv]
    field_simp
  have huv' : inner ℝ (r⁻¹ • u) (r⁻¹ • v) = 0 := by
    simp only [real_inner_smul_left,inner_smul_right,huv,mul_zero]
  obtain ⟨R,hR,hRi,hRj⟩ := orthogonalMatrix_two_rows i j hij (r⁻¹ • u) (r⁻¹ • v) hun hvn huv'
  refine ⟨r,R,hr,hR,?_⟩
  intro a
  rw [hRi a,hRj a]
  change z a = (r:ℂ)*(((r⁻¹*(z a).re:ℝ):ℂ)+Complex.I*((r⁻¹*(z a).im:ℝ):ℂ))
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr0,← mul_assoc]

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

namespace HarmonicCounterexample.Berger.ComplexStructure
open Matrix
variable {s : ℕ}

lemma splitFieldMatrix_transpose (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ)
    (a b : Fin s ⊕ Fin s) :
    splitFieldMatrix Rᵀ (Sum.swap b) (Sum.swap a) = splitFieldMatrix R a b := by
  rw [splitFieldMatrix_apply,splitFieldMatrix_apply]
  rcases a with a | a <;> rcases b with b | b
  all_goals
    simp only [Sum.swap_inl,Sum.swap_inr,coordinatePlane,coordinateSign,
      Sum.elim_inl,Sum.elim_inr,id_eq,Matrix.transpose_apply]
    ring

end HarmonicCounterexample.Berger.ComplexStructure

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

namespace HarmonicCounterexample.Control
open Matrix HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators
variable {s : ℕ}

/-- The null cone in complex split coordinates is the actual real orthogonal
orbit of the first isotropic coordinate, up to a nonzero real scale. -/
lemma split_null_row_orbit (i : Fin s) (a : (Fin s ⊕ Fin s) → ℂ)
    (ha : ∑ j : Fin s,a (.inl j)*a (.inr j) = 0) (hn : a ≠ 0) :
    ∃ (r : ℝ) (R : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ),
      0 < r ∧ Rᵀ*R = 1 ∧ ∀ b,a b = (r:ℂ)*splitFieldMatrix R (.inl i) b := by
  let z : (Fin s ⊕ Fin s) → ℂ := Sum.elim
    (fun j => a (.inl j)+a (.inr j))
    (fun j => Complex.I*(a (.inl j)-a (.inr j)))
  have hz : ∑ b : Fin s ⊕ Fin s,z b*z b = 0 := by
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
    have he : ∀ j : Fin s,z (.inl j)*z (.inl j)+z (.inr j)*z (.inr j) =
        4*(a (.inl j)*a (.inr j)) := by
      intro j
      dsimp [z]
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [he,← Finset.mul_sum,ha,mul_zero]
  have hzn : z ≠ 0 := by
    intro h
    apply hn
    funext b
    rcases b with j | j
    all_goals
      have h1 := congrFun h (.inl j)
      have h2 := congrFun h (.inr j)
      change a (.inl j)+a (.inr j)=0 at h1
      change Complex.I*(a (.inl j)-a (.inr j))=0 at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
    · change a (.inl j) = 0
      linear_combination (h1+h3)/2
    · change a (.inr j) = 0
      linear_combination (h1-h3)/2
  obtain ⟨r,R,hr,hR,hzR⟩ := nullVector_orthogonal_frame (.inl i) (.inr i) (by simp) z hz hzn
  refine ⟨r,R,hr,hR,?_⟩
  rintro (j | j)
  all_goals
    have hx := hzR (.inl j)
    have hy := hzR (.inr j)
    dsimp [z] at hx hy
    rw [splitFieldMatrix_apply]
    simp only [coordinatePlane,coordinateSign,Sum.elim_inl,Sum.elim_inr,id_eq]
  · linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring)) (hx-Complex.I*hy)/2
  · linear_combination (norm := (ring_nf; rw [Complex.I_sq]; ring)) (hx+Complex.I*hy)/2

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_ComplexHarmonics
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStar _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStarModule _root_.OAI.HarmonicCounterexample.Control.piLieRing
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
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

lemma conjugate_quadric : conjugate (quadric ι) = quadric ι := by
  simp [quadric,conjugate,MvPolynomial.map_X]

/-- A harmonic multiple of the isotropic quadratic is zero. Positivity is
proved in the actual coefficient algebra by the Hermitian Fischer form. -/
theorem harmonic_quadric_multiple {P : SplitPolynomial ι}
    (hP : mixedLaplacian P = 0) (hdiv : quadric ι ∣ P) : P = 0 := by
  obtain ⟨Q,hQ⟩ := hdiv
  apply fischer_definite
  have hc : conjugate P = quadric ι * conjugate Q := by
    rw [hQ, map_mul, conjugate_quadric]
  rw [fischer_symm, hc, fischer_quadric, hP, map_zero]

/-- The orbit-spanning divisibility step from the manuscript, now obtained
from the pinned Nullstellensatz and a proved irreducible actual quadric. -/
theorem quadric_dvd_of_vanishing [Nontrivial ι] (P : SplitPolynomial ι)
    (hP : ∀ a : (ι ⊕ ι) → ℂ,MvPolynomial.eval a (quadric ι) = 0 →
      MvPolynomial.eval a P = 0) : quadric ι ∣ P := by
  let I : Ideal (SplitPolynomial ι) := Ideal.span {quadric ι}
  have hp : Prime (quadric ι) := irreducible_iff_prime.1 quadric_irreducible
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hm : P ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) := by
    intro a ha
    apply hP a
    have hz := ha (quadric ι) (Ideal.subset_span (Set.mem_singleton _))
    simpa using hz
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hm
  exact Ideal.mem_span_singleton.1 hm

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {σ : Type*} [Fintype σ]

lemma factorialWeight_mul_multinomial (d : σ →₀ ℕ) :
    factorialWeight d * (d.multinomial:ℂ) = (d.sum (fun _ v => v)).factorial := by
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  have hd : (∑ i : σ,d i) = d.sum (fun _ v => v) := by
    rw [Finsupp.sum_fintype]; intro; rfl
  have h := Nat.multinomial_spec Finset.univ d
  rw [hd] at h
  unfold factorialWeight
  exact_mod_cast h

lemma fischer_linearForm_pow {P : MvPolynomial σ ℂ} {l : ℕ}
    (hP : P.IsHomogeneous l) (a : σ → ℂ) :
    fischer P (linearForm a ^ l) = (l.factorial:ℂ)*MvPolynomial.eval a P := by
  classical
  rw [fischer_apply,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he : d.sum (fun _ v => v) = l := (hP.degree_eq_sum_deg_support hd).symm
  rw [linearForm,coeff_linearCombination_X_pow_of_fintype,ite_eq_left he]
  rw [show P.coeff d * factorialWeight d * ((d.multinomial:ℂ)*d.prod (fun r m => a r^m)) =
    P.coeff d * (factorialWeight d*(d.multinomial:ℂ))*d.prod (fun r m => a r^m) by ring,
    factorialWeight_mul_multinomial,he]
  change P.coeff d * (l.factorial:ℂ) * (∏ i ∈ d.support,a i^d i) = _
  ring

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- No nonzero homogeneous harmonic polynomial can annihilate every isotropic
power. This is the actual polynomial producer in the orbit-span argument. -/
theorem harmonic_eq_zero_of_isotropic_pairing {P : SplitPolynomial ι} {l : ℕ}
    (hP : P.IsHomogeneous l) (hΔ : mixedLaplacian P = 0)
    (hpair : ∀ a : (ι ⊕ ι) → ℂ,MvPolynomial.eval a (quadric ι) = 0 →
      fischer P (linearForm a ^ l) = 0) : P = 0 := by
  apply harmonic_quadric_multiple hΔ
  apply quadric_dvd_of_vanishing
  intro a ha
  have h := hpair a ha
  rw [fischer_linearForm_pow hP] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast Nat.factorial_ne_zero l)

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp Module
open scoped BigOperators
variable {σ : Type*} [Fintype σ]

variable {ι : Type*} [Fintype ι]

lemma spaceFischer_surjective (l : ℕ) : Function.Surjective (spaceFischer (ι := ι) l) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := harmonicSpace ι l)).symm).1
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro P hP
  apply Subtype.ext
  apply fischer_definite
  exact congrArg (fun f : Module.Dual ℂ (harmonicSpace ι l) =>
    f ⟨conjugate P,conjugate_mem_harmonicSpace P.property⟩) hP

/-- The full isotropic-power span is proved by actual coefficient duality and
the prime quadric ideal, without importing a representation-theoretic axiom. -/
theorem isotropicPowers_span [Nontrivial ι] (l : ℕ) :
    Submodule.span ℂ (Set.range (isotropicPower (ι := ι) l)) = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.1
  apply (Submodule.eq_bot_iff _).2
  intro f hf
  obtain ⟨P,rfl⟩ := spaceFischer_surjective l f
  have hz : (P : SplitPolynomial ι) = 0 := by
    apply harmonic_eq_zero_of_isotropic_pairing P.property.1 P.property.2
    intro a ha
    exact (Submodule.mem_dualAnnihilator _).1 hf (isotropicPower l ⟨a,ha⟩)
      (Submodule.subset_span (Set.mem_range_self _))
  have hp : P=0 := Subtype.ext hz
  rw [hp,map_zero]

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Module
variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- Algebraic replacement for the manuscript's real-analytic density step.
On the actual isotropic-power orbit, the product of two nonzero linear
functionals cannot vanish identically. The proof uses the prime quadric. -/
theorem power_product_zero (l : ℕ) (f g : Module.Dual ℂ (harmonicSpace ι l))
    (hf : f ≠ 0)
    (h : ∀ a,f (isotropicPower l a)*g (isotropicPower l a) = 0) : g = 0 := by
  obtain ⟨P,rfl⟩ := spaceFischer_surjective l f
  obtain ⟨Q,rfl⟩ := spaceFischer_surjective l g
  have hdiv : quadric ι ∣ (P : SplitPolynomial ι)*(Q : SplitPolynomial ι) := by
    apply quadric_dvd_of_vanishing
    intro a ha
    have he := h ⟨a,ha⟩
    change fischer (P : SplitPolynomial ι) (linearForm a^l)*
      fischer (Q : SplitPolynomial ι) (linearForm a^l) = 0 at he
    rw [fischer_linearForm_pow P.property.1,fischer_linearForm_pow Q.property.1] at he
    rw [map_mul]
    have hc : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    apply (mul_eq_zero.1 he).elim
    · intro hp; exact mul_eq_zero_of_left ((mul_eq_zero.1 hp).resolve_left hc) _
    · intro hq; exact mul_eq_zero_of_right _ ((mul_eq_zero.1 hq).resolve_left hc)
  have hprime : Prime (quadric ι) := irreducible_iff_prime.1 quadric_irreducible
  rcases hprime.dvd_or_dvd hdiv with hp | hq
  · have hz : P=0 := Subtype.ext (harmonic_quadric_multiple P.property.2 hp)
    exact (hf (by rw [hz,map_zero])).elim
  · have hz : Q=0 := Subtype.ext (harmonic_quadric_multiple Q.property.2 hq)
    rw [hz,map_zero]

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
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]

lemma wedgeLeft_apply (B : W →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (u v : W) :
    wedgeLeft B u v = outer B u v-outer B v u := rfl

lemma wedgeLeft_flip (B : W →ₗ[𝕜] W →ₗ[𝕜] 𝕜) (u v : W) :
    wedgeLeft B u v = -wedgeLeft B v u := by simp [wedgeLeft_apply]

lemma bracket_outer (B : W →ₗ[𝕜] W →ₗ[𝕜] 𝕜)
    (hB : ∀ x y,B x y = B y x) (u v : W) :
    ⁅outer B u u,outer B v v⁆ = B u v • wedgeLeft B u v := by
  ext x
  simp only [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,outer_apply,
    map_smul,smul_smul,LinearMap.smul_apply,wedgeLeft_apply,smul_sub]
  rw [hB v u]
  module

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

namespace HarmonicCounterexample.ComplexAngular
open Module HarmonicCounterexample.Control
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [Nontrivial ι] {l : ℕ}

/-- From all orbit rank-one operators to every skew operator, with neither an
unproved density principle nor an assumed Lie saturation step. -/
theorem wedges_mem_of_isotropic_rankones
    (L : LieSubalgebra ℂ (Module.End ℂ (harmonicSpace ι l)))
    (B : harmonicSpace ι l →ₗ[ℂ] Module.Dual ℂ (harmonicSpace ι l))
    (hB : ∀ x y,B x y = B y x) (hinj : Function.Injective B)
    (hL : ∀ a,outer B (isotropicPower l a) (isotropicPower l a) ∈ L) :
    ∀ u v,wedgeLeft B u v ∈ L := by
  have hu (a) (v : harmonicSpace ι l) : wedgeLeft B (isotropicPower l a) v ∈ L := by
    let u := isotropicPower l a
    by_cases hu0 : u = 0
    · rw [show isotropicPower l a = 0 from hu0,wedgeLeft_flip,map_zero]
      exact L.neg_mem L.zero_mem
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L.toSubmodule _).1
    intro f hf
    have hz : f.comp (wedgeLeft B u) = 0 := by
      apply power_product_zero l (B u) _ (fun he => hu0 (hinj (he.trans (map_zero B).symm)))
      intro b
      have hm := L.lie_mem (hL a) (hL b)
      rw [bracket_outer B hB] at hm
      have he := (Submodule.mem_dualAnnihilator f).1 hf _ hm
      simpa only [map_smul,smul_eq_mul,LinearMap.comp_apply,u] using he
    exact congrArg (fun g : Module.Dual ℂ (harmonicSpace ι l) => g v) hz
  intro u v
  have hspan : u ∈ Submodule.span ℂ (Set.range (isotropicPower (ι := ι) l)) := by
    rw [isotropicPowers_span]; trivial
  induction hspan using Submodule.span_induction with
  | mem w hw => obtain ⟨a,rfl⟩ := hw; exact hu a v
  | zero => rw [wedgeLeft_flip,map_zero]; exact L.neg_mem L.zero_mem
  | add u w _ _ hu hw =>
    rw [wedgeLeft_flip,map_add]
    apply L.neg_mem
    apply L.add_mem
    · rw [wedgeLeft_flip]; exact L.neg_mem hu
    · rw [wedgeLeft_flip]; exact L.neg_mem hw
  | smul c w _ hw =>
    rw [wedgeLeft_flip,map_smul]
    apply L.neg_mem
    apply L.smul_mem
    rw [wedgeLeft_flip]
    exact L.neg_mem hw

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

lemma fischer_C (c : ℂ) (P : SplitPolynomial ι) : fischer (C c) P = c*P.coeff 0 := by
  rw [show C c = monomial 0 c from rfl,fischer_monomial]
  simp [factorialWeight]

lemma fischer_swapPolynomial (P Q : SplitPolynomial ι) :
    fischer (swapPolynomial P) Q = fischer P (swapPolynomial Q) := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C c =>
    change fischer (rename Sum.swap (C c)) Q = _
    rw [rename_C,fischer_C,fischer_C]
    congr 1
    exact (constantCoeff_rename Sum.swap Q).symm
  | add P R hp hr => simp only [map_add,LinearMap.add_apply,hp,hr]
  | mul_X P i hp =>
    rw [map_mul,swapPolynomial_X,fischer_mul_X,hp,fischer_mul_X,
      swapPolynomial_pderiv,Sum.swap_swap]

lemma roundPairing_apply (l : ℕ) (P Q : harmonicSpace ι l) :
    roundPairing l P Q = fischer (swapPolynomial (P : SplitPolynomial ι)) (Q : SplitPolynomial ι) := rfl

lemma roundPairing_symm (l : ℕ) (P Q : harmonicSpace ι l) :
    roundPairing l P Q = roundPairing l Q P := by
  rw [roundPairing_apply,roundPairing_apply,fischer_swapPolynomial,fischer_symm]

lemma roundPairing_injective (l : ℕ) : Function.Injective (roundPairing (ι := ι) l) := by
  have hf : Function.Injective (spaceFischer (ι := ι) l) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℂ) (V := harmonicSpace ι l)).symm).2 (spaceFischer_surjective l)
  exact hf.comp (spaceSwap l).injective

lemma eval_swap_linearForm (a : (ι ⊕ ι) → ℂ) :
    MvPolynomial.eval a (swapPolynomial (linearForm a)) =
      2*MvPolynomial.eval a (quadric ι) := by
  change MvPolynomial.eval a (rename Sum.swap (linearForm a)) = _
  simp only [linearForm,quadric,map_sum,map_add,smul_eq_C_mul,map_mul,rename_C,
    rename_X,eval_X,eval_C,Fintype.sum_sum_type,Sum.swap_inl,Sum.swap_inr]
  rw [show (∑ i : ι,a (Sum.inr i)*a (Sum.inl i)) =
      ∑ i : ι,a (Sum.inl i)*a (Sum.inr i) from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring

lemma roundPairing_isotropicPower (l : ℕ) (hl : 0 < l)
    (a : {a : (ι ⊕ ι) → ℂ | MvPolynomial.eval a (quadric ι) = 0}) :
    roundPairing l (isotropicPower l a) (isotropicPower l a) = 0 := by
  rw [roundPairing_apply]
  change fischer (swapPolynomial (linearForm a.1 ^ l)) (linearForm a.1 ^ l) = 0
  have hh := (swapPolynomial_mem_harmonicSpace (isotropicPower l a).property).1
  dsimp only [isotropicPower] at hh
  rw [fischer_linearForm_pow hh,map_pow,map_pow,eval_swap_linearForm,a.property,
    mul_zero,zero_pow hl.ne',mul_zero]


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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Finsupp
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma linearForm_single (i : ι) : linearForm (Pi.single i (1:ℂ)) = X i := by
  simp [linearForm,Pi.single_apply]

omit [DecidableEq ι] in
lemma factorialWeight_single (i : ι) (l : ℕ) : factorialWeight (Finsupp.single i l) = (l.factorial:ℂ) := by
  unfold factorialWeight
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

lemma homogeneous_eval_single {l : ℕ} {P : MvPolynomial ι ℂ}
    (hP : P.IsHomogeneous l) (i : ι) :
    MvPolynomial.eval (Pi.single i 1) P = P.coeff (Finsupp.single i l) := by
  have h := fischer_linearForm_pow hP (Pi.single i 1)
  rw [linearForm_single,X_pow_eq_monomial,fischer_symm,fischer_monomial,
    one_mul,factorialWeight_single] at h
  exact (mul_left_cancel₀ (show (l.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero l) h).symm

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
open MvPolynomial Matrix HarmonicCounterexample.ComplexAngular
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma eval_linearChange (M : Matrix ι ι ℂ) (a : ι → ℂ) (P : MvPolynomial ι ℂ) :
    MvPolynomial.eval a (linearChange M P) = MvPolynomial.eval (M *ᵥ a) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linearChange]
  | add P Q hp hq => simp only [map_add,hp,hq]
  | mul_X P i hp =>
    simp only [map_mul,hp,linearChange_X,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_X,Matrix.mulVec,dotProduct]

lemma coeff_pure_linearChange (l : ℕ) (M : Matrix ι ι ℂ)
    (P : homogeneousSubmodule ι ℂ l) (i : ι) :
    (linearChange M P.1).coeff (Finsupp.single i l) = MvPolynomial.eval (fun j => M j i) P.1 := by
  rw [← homogeneous_eval_single (linearChange_homogeneous P.2 M) i,eval_linearChange]
  have he : M *ᵥ Pi.single i 1 = fun j => M j i := by
    funext j
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [he]

lemma matrixUnit_homogeneous_apply (l : ℕ) (μ ν : MonomialIndex ι l)
    (P : homogeneousSubmodule ι ℂ l) :
    (((LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm (single μ ν (1:ℂ))) P).1 =
      P.1.coeff ν.1 • monomial μ.1 1 := by
  let B := homogeneousBasis (𝕜 := ℂ) (ι := ι) l
  have he : (LinearMap.toMatrixAlgEquiv B).symm (single μ ν (1:ℂ)) =
      ((B.coord ν).smulRight (B μ)) := by
    apply (LinearMap.toMatrixAlgEquiv B).injective
    rw [AlgEquiv.apply_symm_apply]
    ext a b
    change single μ ν (1:ℂ) a b = (LinearMap.toMatrix B B ((B.coord ν).smulRight (B μ))) a b
    simp [LinearMap.toMatrix_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply,
      Module.Basis.repr_self,Matrix.single_apply,Finsupp.single_apply]
    split_ifs <;> simp_all
  rw [he]
  change ((B.repr P ν) • B μ).1 = _
  rw [show (B.repr P ν) = P.1.coeff ν.1 from homogeneousBasis_repr l P ν]
  change P.1.coeff ν.1 • (B μ).1 = _
  rw [homogeneousBasis_val]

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma homogeneous_eval_smul {l : ℕ} {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous l)
    (c : ℂ) (x : ι → ℂ) : MvPolynomial.eval (c • x) P = c^l*MvPolynomial.eval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => arg 2; rw [P.as_sum]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : Finsupp.degree d = l := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.1 hd)
  simp only [eval_monomial,Finsupp.prod,Pi.smul_apply,smul_eq_mul,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_apply,hdeg]
  ring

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
open Matrix MvPolynomial HarmonicCounterexample.ComplexAngular
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s : ℕ}

lemma homogeneousPowerRankOne_apply_val (l : ℕ) (a : (Fin s ⊕ Fin s) → ℂ)
    (P : homogeneousSubmodule (Fin s ⊕ Fin s) ℂ l) :
    (homogeneousPowerRankOne l a P).1 =
      MvPolynomial.eval (a ∘ Sum.swap) P.1 • linearForm a^l := rfl

lemma angular_conjugate_endpoint (l : ℕ)
    (R : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ) :
    angularChange l R*single (pureMonomial true l) (pureMonomial false l) (1:ℂ)*angularChange l Rᵀ =
      powerRankOneMatrix l (splitFieldMatrix R (.inl 0)) := by
  apply (LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm.injective
  simp only [map_mul,angularChange,homogeneousChangeMatrix,powerRankOneMatrix,
    AlgEquiv.symm_apply_apply]
  ext P : 1
  apply Subtype.ext
  change linearChange (splitFieldMatrix R)
    ((((LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm
      (single (pureMonomial true l) (pureMonomial false l) (1:ℂ)))
      (homogeneousChange l (splitFieldMatrix Rᵀ) P)).1) = _
  rw [matrixUnit_homogeneous_apply]
  rw [homogeneousChange_apply_val,homogeneousPowerRankOne_apply_val]
  dsimp only [pureMonomial,signedIndex]
  simp only [ite_true, if_true,Bool.false_eq_true,ite_false, if_false]
  rw [map_smul,coeff_pure_linearChange,← X_pow_eq_monomial,map_pow,linearChange_X]
  congr 2
  congr 1
  funext a
  simpa only [Sum.swap_swap,Sum.swap_inl,Function.comp_apply] using
    splitFieldMatrix_transpose R (.inl 0) (Sum.swap a)

lemma powerRankOne_smul (l : ℕ) (a : (Fin s ⊕ Fin s) → ℂ) (c : ℂ) :
    powerRankOneMatrix l (c • a) = (c^l*c^l) • powerRankOneMatrix l a := by
  unfold powerRankOneMatrix
  rw [← map_smul]
  congr 1
  ext P : 1
  apply Subtype.ext
  change MvPolynomial.eval ((c • a) ∘ Sum.swap) P.1 • linearForm (c • a)^l =
    (c^l*c^l) • (MvPolynomial.eval (a ∘ Sum.swap) P.1 • linearForm a^l)
  have he : MvPolynomial.eval ((c • a) ∘ Sum.swap) P.1 =
      c^l*MvPolynomial.eval (a ∘ Sum.swap) P.1 := by
    exact homogeneous_eval_smul P.2 c (a ∘ Sum.swap)
  have hl : linearForm (c • a) = c • linearForm a := by
    simp only [linearForm,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  rw [he,hl,smul_pow,smul_smul,smul_smul]
  congr 1
  ring

lemma powerRankOne_zero (l : ℕ) (hl : 0 < l) :
    powerRankOneMatrix (s := s) l 0 = 0 := by
  have he := powerRankOne_smul l (0 : (Fin s ⊕ Fin s) → ℂ) 0
  simpa only [zero_smul,zero_pow hl.ne',zero_mul] using he

/-- All null-cone polynomial evaluation rank-one operators belong to the ACTUAL
angular Lie algebra in n=16, for every degree l>=2. -/
theorem angularLie_all_rankones (l : ℕ) (hl : 2 ≤ l)
    (a : (Fin 8 ⊕ Fin 8) → ℂ) (ha : ∑ j : Fin 8,a (.inl j)*a (.inr j) = 0) :
    powerRankOneMatrix l a ∈ angularLie l := by
  by_cases hn : a = 0
  · rw [hn,powerRankOne_zero l (by omega)]
    exact (angularLie l).zero_mem
  obtain ⟨r,R,hr,hR,haR⟩ := split_null_row_orbit 0 a ha hn
  have hm := angularLie_orthogonal_conjugate l R hR _ (angularLie_endpoint l hl)
  rw [angular_conjugate_endpoint] at hm
  have he : a = (r:ℂ) • splitFieldMatrix R (.inl 0) := funext haR
  rw [he,powerRankOne_smul]
  exact (angularLie l).smul_mem _ hm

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

lemma traceFreeEnd_one [FiniteDimensional 𝕜 W] [Nontrivial W] :
    traceFreeEnd (1 : Module.End 𝕜 W) = 0 := by
  have hn : (Module.finrank 𝕜 W:𝕜) ≠ 0 := by
    exact_mod_cast ne_of_gt (Module.finrank_pos (R := 𝕜) (M := W))
  simp only [traceFreeEnd,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.trace_one,
    div_self hn,one_smul,sub_self]

lemma traceFreeEnd_sub_scalar [FiniteDimensional 𝕜 W] [Nontrivial W]
    (A : Module.End 𝕜 W) (c : 𝕜) : traceFreeEnd (A-c • 1) = traceFreeEnd A := by
  rw [map_sub,map_smul,traceFreeEnd_one,smul_zero,sub_zero]

lemma liftedTraceLie_restriction (i : W →ₗ[𝕜] V) (hi : Function.Injective i)
    (L : LieSubalgebra 𝕜 (Module.End 𝕜 W)) {A : Module.End 𝕜 V}
    (hA : A ∈ liftedTraceLie i L) {B : Module.End 𝕜 W} (hB : A.comp i = i.comp B) :
    traceFreeEnd B ∈ L := by
  obtain ⟨C,hC,hCL⟩ := hA
  have he : C = B := by
    ext x
    apply hi
    exact congrArg (fun f : W →ₗ[𝕜] V => f x) (hC.symm.trans hB)
  exact he ▸ hCL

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial HarmonicCounterexample.Control
open HarmonicCounterexample.Berger HarmonicCounterexample.Berger.ComplexStructure
open scoped BigOperators

lemma harmonicEmbedding_injective (l : ℕ) : Function.Injective (harmonicEmbedding l) :=
  Submodule.inclusion_injective _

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
open Matrix MvPolynomial HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
open HarmonicCounterexample.Berger.ComplexStructure
attribute [local instance 100] LieRing.ofAssociativeRing

lemma harmonicAngularLie_generator (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    traceFreeEnd (harmonicField l J*harmonicField l J) ∈ harmonicAngularLie l :=
  LieSubalgebra.subset_lieSpan (Set.mem_range_self J)

lemma traceFree_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : traceFree M = M-(M.trace/(Fintype.card ι:ℂ)) • 1 := rfl

lemma angularRepresentation_toMatrix {s : ℕ} (l : ℕ)
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) :
    angularRepresentation l M = LinearMap.toMatrixAlgEquiv (homogeneousBasis l)
      (homogeneousField l (splitFieldMatrix M)) := rfl

lemma angularRepresentation_toEnd {s : ℕ} (l : ℕ)
    (M : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) ℝ) :
    (LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm (angularRepresentation l M) =
      homogeneousField l (splitFieldMatrix M) := by
  rw [angularRepresentation_toMatrix,AlgEquiv.symm_apply_apply]

lemma homogeneous_traceFree_restriction (l : ℕ) (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    (LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm
      (traceFree (angularRepresentation l J.matrix*angularRepresentation l J.matrix)) ∈
      liftedTraceLie (harmonicEmbedding l) (harmonicAngularLie l) := by
  let c : ℂ := Matrix.trace (angularRepresentation l J.matrix*angularRepresentation l J.matrix)/
    Fintype.card (MonomialIndex (Fin 8 ⊕ Fin 8) l)
  refine ⟨harmonicField l J*harmonicField l J-c • 1,?_,?_⟩
  · rw [traceFree_apply,map_sub,map_mul,map_smul,map_one,
      angularRepresentation_toEnd]
    ext P : 1
    apply Subtype.ext
    rfl
  · rw [traceFreeEnd_sub_scalar]
    exact harmonicAngularLie_generator l J

/-- Every operator generated on homogeneous polynomials has precisely the
trace-free restriction generated on the harmonic subspace. -/
lemma angularLie_harmonic_restriction (l : ℕ)
    {A : Matrix (MonomialIndex (Fin 8 ⊕ Fin 8) l) (MonomialIndex (Fin 8 ⊕ Fin 8) l) ℂ}
    (hA : A ∈ angularLie l) :
    (LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm A ∈
      liftedTraceLie (harmonicEmbedding l) (harmonicAngularLie l) := by
  let L := (liftedTraceLie (harmonicEmbedding l) (harmonicAngularLie l)).comap
    (LinearMap.toMatrixAlgEquiv (homogeneousBasis l)).symm.toAlgHom.toLieHom
  have h : angularLie l ≤ L := by
    apply LieSubalgebra.lieSpan_le.2
    rintro _ ⟨J,rfl⟩
    exact homogeneous_traceFree_restriction l J
  exact h hA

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial HarmonicCounterexample.Control
variable {ι : Type*} [Fintype ι]

lemma roundPairing_power_eval (l : ℕ)
    (a : {a : (ι ⊕ ι) → ℂ | MvPolynomial.eval a (quadric ι) = 0})
    (P : harmonicSpace ι l) :
    roundPairing l (isotropicPower l a) P =
      (l.factorial:ℂ)*MvPolynomial.eval (a.1 ∘ Sum.swap) P.1 := by
  rw [roundPairing_symm,roundPairing_apply]
  change fischer (swapPolynomial P.1) (linearForm a.1^l) = _
  rw [fischer_linearForm_pow (swapPolynomial_mem_harmonicSpace P.2).1]
  congr 1
  exact MvPolynomial.eval_rename Sum.swap a.1 P.1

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
open MvPolynomial HarmonicCounterexample.ComplexAngular
attribute [local instance 100] LieRing.ofAssociativeRing

lemma harmonicRankOne_intertwine (l : ℕ)
    (a : {a : (Fin 8 ⊕ Fin 8) → ℂ | MvPolynomial.eval a (quadric (Fin 8)) = 0}) :
    (homogeneousPowerRankOne l a.1).comp (harmonicEmbedding l) =
      (harmonicEmbedding l).comp ((l.factorial:ℂ)⁻¹ •
        outer (roundPairing l) (isotropicPower l a) (isotropicPower l a)) := by
  ext P : 1
  apply Subtype.ext
  change MvPolynomial.eval (a.1 ∘ Sum.swap) P.1 • linearForm a.1^l =
    (l.factorial:ℂ)⁻¹ • (roundPairing l (isotropicPower l a) P • linearForm a.1^l)
  rw [roundPairing_power_eval,smul_smul,← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast Nat.factorial_ne_zero l

/-- Every genuine isotropic-power rank-one operator belongs to the Lie algebra
of trace-free squares on the ACTUAL harmonic polynomial space. -/
theorem harmonicAngularLie_rankones (l : ℕ) (hl : 2 ≤ l)
    (a : {a : (Fin 8 ⊕ Fin 8) → ℂ | MvPolynomial.eval a (quadric (Fin 8)) = 0}) :
    outer (roundPairing l) (isotropicPower l a) (isotropicPower l a) ∈ harmonicAngularLie l := by
  have ha : ∑ j : Fin 8,a.1 (.inl j)*a.1 (.inr j) = 0 := by
    simpa only [Set.mem_ofPred_eq,quadric,map_sum,map_mul,eval_X] using a.2
  have hA := angularLie_harmonic_restriction l (angularLie_all_rankones l hl a.1 ha)
  rw [powerRankOneMatrix,AlgEquiv.symm_apply_apply] at hA
  have h := liftedTraceLie_restriction (harmonicEmbedding l) (harmonicEmbedding_injective l)
    (harmonicAngularLie l) hA (harmonicRankOne_intertwine l a)
  have hz : LinearMap.trace ℂ (harmonicSpace (Fin 8) l)
      (outer (roundPairing l) (isotropicPower l a) (isotropicPower l a)) = 0 := by
    rw [outer,LinearMap.trace_smulRight]
    exact roundPairing_isotropicPower l (by omega) a
  rw [map_smul,traceFreeEnd_eq_self hz] at h
  have hm := (harmonicAngularLie l).smul_mem (l.factorial:ℂ) h
  have hc : (l.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  simpa only [smul_smul,mul_inv_cancel₀ hc,one_smul] using hm

/-- Full skew algebra producer on genuine harmonic polynomials, with the
correct invariant symmetric form in split coordinates. -/
theorem harmonicAngularLie_wedges (l : ℕ) (hl : 2 ≤ l)
    (u v : harmonicSpace (Fin 8) l) :
    wedgeLeft (roundPairing l) u v ∈ harmonicAngularLie l :=
  wedges_mem_of_isotropic_rankones (harmonicAngularLie l) (roundPairing l)
    (roundPairing_symm l) (roundPairing_injective l) (harmonicAngularLie_rankones l hl) u v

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
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A symmetric nondegenerate complex bilinear form has a genuine normalized
basis. This uses square roots in ℂ, not a positive-definiteness assumption. -/
theorem exists_bilinear_orthonormal_basis
    (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ x y,B x y = B y x)
    (hinj : Function.Injective B) :
    ∃ b : Basis (Fin (finrank ℂ W)) ℂ W,
      ∀ i j,B (b i) (b j) = if i=j then 1 else 0 := by
  classical
  have hs : LinearMap.IsSymm B := ⟨hB⟩
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have hsep : B.SeparatingLeft := by
    intro x hx
    apply hinj
    ext y
    simpa only [map_zero,LinearMap.zero_apply] using hx y
  have hn (i) : B (b i) (b i) ≠ 0 := hb.not_isOrtho_basis_self_of_separatingLeft hsep i
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice (fun i => IsAlgClosed.exists_eq_mul_self (B (b i) (b i)))
  have hc0 (i) : c i ≠ 0 := by
    intro h
    apply hn i
    rw [hc i,h,zero_mul]
  let d : Fin (finrank ℂ W) → ℂˣ := fun i => Units.mk0 (c i)⁻¹ (inv_ne_zero (hc0 i))
  refine ⟨b.unitsSMul d,?_⟩
  intro i j
  simp only [Basis.unitsSMul_apply,Units.smul_def,map_smul,LinearMap.smul_apply,smul_eq_mul,
    d,Units.val_mk0]
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,hc i]
    field_simp [hc0]
  · rw [ite_eq_right hij,hb hij,mul_zero,mul_zero]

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
open Module Matrix
open scoped BigOperators
variable {W ι : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι] [DecidableEq ι]

lemma bilin_basis_repr (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (b : Basis ι ℂ W)
    (hb : ∀ i j,B (b i) (b j) = if i=j then 1 else 0) (u : W) (j : ι) :
    B u (b j) = b.repr u j := by
  conv_lhs => rw [← b.sum_repr u]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hb]
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true, if_true]

lemma bilin_basis_pairing (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (b : Basis ι ℂ W)
    (hb : ∀ i j,B (b i) (b j) = if i=j then 1 else 0) (u v : W) :
    B u v = ∑ j : ι,b.repr u j*b.repr v j := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,bilin_basis_repr B b hb]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma real_matrix_complex_orthogonal (R : Matrix ι ι ℝ) (hR : Rᵀ*R=1) :
    (R.map Complex.ofReal)ᵀ*R.map Complex.ofReal = 1 := by
  change (R.map (Complex.ofRealHom))ᵀ * R.map (Complex.ofRealHom) = 1
  rw [← Matrix.transpose_map,← Matrix.map_mul, hR]
  simp

/-- An arbitrary nonzero null vector admits genuine normalized bilinear
coordinates u=r(e_i+I e_j). The orthogonal change is constructed from its real
and imaginary coefficient vectors. -/
theorem exists_bilinear_null_basis (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (b : Basis ι ℂ W)
    (hb : ∀ i j,B (b i) (b j) = if i=j then 1 else 0)
    (i j : ι) (hij : i ≠ j) (u : W) (hu : B u u=0) (hn : u ≠ 0) :
    ∃ (b' : Basis ι ℂ W) (r : ℝ),0 < r ∧
      (∀ a c,B (b' a) (b' c) = if a=c then 1 else 0) ∧
       u = (r:ℂ) • (b' i+Complex.I • b' j) := by
  have hz : ∑ a : ι,b.repr u a*b.repr u a = 0 := (bilin_basis_pairing B b hb u u).symm.trans hu
  have hzn : (fun a => b.repr u a) ≠ 0 := by
    intro h
    apply hn
    apply b.repr.injective
    ext a
    simpa using congrFun h a
  obtain ⟨r,R,hr,hR,hzR⟩ := nullVector_orthogonal_frame i j hij _ hz hzn
  let C : Matrix ι ι ℂ := R.map Complex.ofReal
  have hC : Cᵀ*C=1 := real_matrix_complex_orthogonal R hR
  have hC' : C*Cᵀ=1 := mul_eq_one_comm.1 hC
  let e : W ≃ₗ[ℂ] W := Matrix.toLinOfInv b b hC hC'
  let b' : Basis ι ℂ W := b.map e
  have he (a) : b' a = ∑ k : ι,C a k • b k := by
    change Matrix.toLin b b Cᵀ (b a) = _
    rw [Matrix.toLin_self]
    rfl
  refine ⟨b',r,hr,?_,?_⟩
  · intro a c
    rw [he a]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    have hrow (x) : B (b x) (b' c) = C c x := by
      rw [he c]
      simp only [map_sum,map_smul,smul_eq_mul,hb]
      simp
    simp only [hrow]
    have h := congrArg (fun M : Matrix ι ι ℂ => M a c) hC'
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h
  · rw [he i,he j,Finset.smul_sum,← Finset.sum_add_distrib,Finset.smul_sum]
    rw [← b.sum_repr u]
    apply Finset.sum_congr rfl
    intro a _
    simp only [smul_smul,← add_smul]
    congr 1
    exact hzR a

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_LieSaturation
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStar _root_.OAI.HarmonicCounterexample.ComplexAngular.harmonicSpaceStarModule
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

namespace HarmonicCounterexample.Control
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma single_bracket (i j k m : ι) :
    ⁅single i j (1:ℂ),single k m (1:ℂ)⁆ =
      (if j=k then single i m 1 else 0)-(if m=i then single k j 1 else 0) := by
  rw [Ring.lie_def]
  by_cases h : j=k <;> by_cases h' : m=i
  · subst k; subst m; simp [single_mul_single_same]
  · subst k; simp [h',single_mul_single_same,single_mul_single_of_ne (1:ℂ) j m i h' (1:ℂ)]
  · subst m; simp [h,single_mul_single_same,single_mul_single_of_ne (1:ℂ) i j k h (1:ℂ)]
  · simp [h,h',single_mul_single_of_ne (1:ℂ) i j k h (1:ℂ),
      single_mul_single_of_ne (1:ℂ) k m i h' (1:ℂ)]

lemma skew_symmetric_bracket (i j : ι) :
    ⁅skewUnit i j,symmetricUnit i j⁆ = (2:ℂ) • diagonalDifference i j := by
  simp [skewUnit,symmetricUnit,diagonalDifference,lie_add,sub_lie,single_bracket]
  module

lemma skew_path_bracket (i a j : ι) (hia : i ≠ a) (hij : i ≠ j) (haj : a ≠ j) :
    ⁅skewUnit i a,symmetricUnit a j⁆ = symmetricUnit i j := by
  simp [skewUnit,symmetricUnit,lie_add,sub_lie,single_bracket,hia,hia.symm,hij,hij.symm,
    haj,haj.symm]

lemma skew_diagonal_bracket (i j : ι) (d : ι → ℂ) :
    ⁅skewUnit i j,diagonal d⁆ = (d j-d i) • symmetricUnit i j := by
  ext a b
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    skewUnit,symmetricUnit,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    single_apply]
  by_cases h : i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩ := h
    simp only [true_and,ite_true, if_true]
    by_cases h' : i=j
    · subst j; simp only [and_self,ite_true, if_true] <;> ring
    · simp only [h',and_false,ite_false, if_false] <;> ring
  · by_cases h' : j=a ∧ i=b
    · obtain ⟨rfl,rfl⟩ := h'
      simp only [h,ite_false, if_false,and_self,ite_true, if_true] <;> ring
    · simp only [h,h',ite_false, if_false] <;> ring

omit [Fintype ι] in
lemma diagonalDifference_eq_diagonal (i j : ι) :
    diagonalDifference i j = diagonal (fun k => (if i=k then 1 else 0)-(if j=k then 1 else 0)) := by
  ext a b
  simp [diagonalDifference,single_apply,diagonal_apply]
  split_ifs <;> aesop

lemma double_skew_null_difference (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ⁅skewUnit a c,⁅skewUnit a c,nullRank a b⁆⁆-
      ⁅skewUnit b c,⁅skewUnit b c,nullRank a b⁆⁆ =
      (-2:ℂ) • (diagonalDifference a c+diagonalDifference b c) := by
  simp only [skewUnit,nullRank,diagonalDifference,symmetricUnit,lie_add,lie_sub,sub_lie,
    lie_smul,single_bracket]
  simp only [hab,hac,hbc,hab.symm,hac.symm,hbc.symm,ite_false, if_false,ite_true, if_true,
    lie_zero,sub_zero,zero_sub,smul_sub,smul_add,smul_neg]
  simp only [single_bracket,hab,hac,hbc,hab.symm,hac.symm,hbc.symm,ite_false, if_false,ite_true, if_true]
  module

lemma diagonal_two_mem (L : LieSubalgebra ℂ (Matrix ι ι ℂ))
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hskew : ∀ i j,skewUnit i j ∈ L) (hn : nullRank a b ∈ L) :
    diagonalDifference a c+diagonalDifference b c ∈ L := by
  have he := L.sub_mem (L.lie_mem (hskew a c) (L.lie_mem (hskew a c) hn))
    (L.lie_mem (hskew b c) (L.lie_mem (hskew b c) hn))
  rw [double_skew_null_difference a b c hab hac hbc] at he
  have h := L.smul_mem ((-2:ℂ)⁻¹) he
  norm_num only [smul_smul,inv_mul_cancel₀ (by norm_num : (-2:ℂ) ≠ 0),one_smul] at h
  exact h

/-- Off-diagonal units and diagonal differences span the actual trace-zero
matrices, with no dimension or simplicity assumption. -/
theorem tracefree_mem_of_units (L : LieSubalgebra ℂ (Matrix ι ι ℂ)) (a : ι)
    (hoff : ∀ i j,i ≠ j → single i j (1:ℂ) ∈ L)
    (hdiag : ∀ i,diagonalDifference i a ∈ L) {X : Matrix ι ι ℂ} (hX : trace X=0) : X ∈ L := by
  have hm : (∑ i : ι,∑ j : ι,
      (single i j (X i j)-(if i=j then single a a (X i i) else 0))) ∈ L := by
    apply L.sum_mem; intro i _
    apply L.sum_mem; intro j _
    change (single i j (X i j)-(if i=j then single a a (X i i) else 0)) ∈ L
    by_cases hij : i=j
    · subst j
      simpa only [ite_true, if_true,diagonalDifference,smul_sub,smul_single,smul_eq_mul,mul_one]
        using L.smul_mem (X i i) (hdiag i)
    · simpa only [hij,ite_false, if_false,sub_zero,smul_single,smul_eq_mul,mul_one]
        using L.smul_mem (X i j) (hoff i j hij)
  have he : (∑ i : ι,∑ j : ι,
      (single i j (X i j)-(if i=j then single a a (X i i) else 0))) = X := by
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
    rw [← Matrix.matrix_eq_sum_single X]
    have hz : (∑ i : ι,single a a (X i i)) = 0 := by
      have hr (i : ι) : single a a (X i i) = X i i • single a a (1:ℂ) := by simp
      simp only [hr,← Finset.sum_smul]
      change trace X • single a a (1:ℂ) = 0
      rw [hX,zero_smul]
    rw [hz,sub_zero]
  exact he ▸ hm


lemma unsmul_mem {L : LieSubalgebra ℂ (Matrix ι ι ℂ)} {c : ℂ} (hc : c ≠ 0)
    {X : Matrix ι ι ℂ} (h : c • X ∈ L) : X ∈ L := by
  have he := L.smul_mem c⁻¹ h
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using he

/-- The full trace-free algebra already follows by brackets from all skew
operators and one null rank-one operator. This is a direct algebraic replacement
for the manuscript's second use of special-orthogonal exponentials. -/
theorem tracefree_mem_of_skews_and_null (L : LieSubalgebra ℂ (Matrix ι ι ℂ))
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hskew : ∀ i j,skewUnit i j ∈ L) (hn : nullRank a b ∈ L)
    {X : Matrix ι ι ℂ} (hX : trace X=0) : X ∈ L := by
  let d : ι → ℂ := fun i => (if a=i then 1 else 0)+(if b=i then 1 else 0)-
    2*(if c=i then 1 else 0)
  have he : diagonalDifference a c+diagonalDifference b c = diagonal d := by
    rw [diagonalDifference_eq_diagonal,diagonalDifference_eq_diagonal,diagonal_add]
    congr 1
    funext i
    dsimp [d]
    ring
  have hd : diagonal d ∈ L := he ▸ diagonal_two_mem L a b c hab hac hbc hskew hn
  have hdc : d c = -2 := by simp [d,hac,hbc]
  have hstar (i : ι) (hic : i ≠ c) : symmetricUnit c i ∈ L := by
    have hm := L.lie_mem (hskew c i) hd
    rw [skew_diagonal_bracket,hdc] at hm
    apply unsmul_mem (X := symmetricUnit c i) (h := hm)
    by_cases hai : a=i
    · subst i; norm_num [d,hab,hab.symm,hac,hac.symm]
    by_cases hbi : b=i
    · subst i; norm_num [d,hab,hab.symm,hbc,hbc.symm]
    · norm_num [d,hai,hbi,hic.symm]
  have hsymm (i j : ι) : symmetricUnit i j = symmetricUnit j i := add_comm _ _
  have hdiag (i : ι) : diagonalDifference i c ∈ L := by
    by_cases hic : i=c
    · subst i; simpa only [diagonalDifference,sub_self] using L.zero_mem
    have hm := L.lie_mem (hskew i c) (show symmetricUnit i c ∈ L from hsymm c i ▸ hstar i hic)
    rw [skew_symmetric_bracket] at hm
    exact unsmul_mem (by norm_num) hm
  have hoff (i j : ι) (hij : i ≠ j) : single i j (1:ℂ) ∈ L := by
    have hs : symmetricUnit i j ∈ L := by
      by_cases hic : i=c
      · subst i; exact hstar j hij.symm
      by_cases hjc : j=c
      · subst j; exact hsymm c i ▸ hstar i hic
      have hm := L.lie_mem (hskew i c) (hstar j hjc)
      rw [skew_path_bracket i c j hic hij (Ne.symm hjc)] at hm
      exact hm
    have hm := L.smul_mem (1/2:ℂ) (L.add_mem hs (hskew i j))
    have he' : (1/2:ℂ) • (symmetricUnit i j+skewUnit i j) = single i j (1:ℂ) := by
      unfold symmetricUnit skewUnit
      module
    exact he' ▸ hm
  exact tracefree_mem_of_units L c hoff hdiag hX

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

namespace HarmonicCounterexample.Control
open Module Matrix
open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
variable {W ι : Type*} [AddCommGroup W] [Module ℂ W] [Fintype ι] [DecidableEq ι]

lemma outer_bilinear_matrix (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (b : Basis ι ℂ W)
    (hb : ∀ i j,B (b i) (b j) = if i=j then 1 else 0) (u v : W) :
    LinearMap.toMatrixAlgEquiv b (outer B u v) = Matrix.vecMulVec (b.repr u) (b.repr v) := by
  change LinearMap.toMatrix b b ((B v).smulRight u) = _
  rw [LinearMap.toMatrix_smulRight]
  congr 1
  funext j
  exact bilin_basis_repr B b hb v j

lemma wedge_basis_matrix (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (b : Basis ι ℂ W)
    (hb : ∀ i j,B (b i) (b j) = if i=j then 1 else 0) (i j : ι) :
    LinearMap.toMatrixAlgEquiv b (wedgeLeft B (b i) (b j)) = skewUnit i j := by
  rw [wedgeLeft_apply,map_sub,outer_bilinear_matrix B b hb,outer_bilinear_matrix B b hb]
  ext a c
  simp only [Basis.repr_self,Matrix.vecMulVec_apply,Finsupp.single_apply,skewUnit,
    Matrix.sub_apply,Matrix.single_apply]
  by_cases hia : i=a <;> by_cases hjc : j=c <;> by_cases hja : j=a <;> by_cases hic : i=c <;>
    simp_all

lemma outer_null_basis_matrix (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (b : Basis ι ℂ W)
    (hb : ∀ i j,B (b i) (b j) = if i=j then 1 else 0) (i j : ι) (r : ℂ) :
    LinearMap.toMatrixAlgEquiv b
      (outer B (r • (b i+Complex.I • b j)) (r • (b i+Complex.I • b j))) =
      (r*r) • nullRank i j := by
  rw [outer_bilinear_matrix B b hb]
  ext a c
  simp only [map_smul,map_add,Basis.repr_self,Finsupp.add_apply,Finsupp.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul,Finsupp.single_apply,nullRank,diagonalDifference,
    symmetricUnit,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.single_apply]
  by_cases hia : i=a <;> by_cases hjc : j=c <;> by_cases hja : j=a <;> by_cases hic : i=c
  all_goals simp_all <;> ring_nf <;> simp only [Complex.I_sq] <;> ring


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

namespace HarmonicCounterexample.Control
open Module Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Full complex special-linear saturation from all actual bilinear wedges and
one nonzero null rank one. All coordinate changes and brackets are proved. -/
theorem tracefree_mem_of_bilinear_wedges_null
    (L : LieSubalgebra ℂ (Module.End ℂ W))
    (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (hB : ∀ x y,B x y = B y x)
    (hinj : Function.Injective B) (hdim : 3 ≤ finrank ℂ W)
    (hskew : ∀ u v,wedgeLeft B u v ∈ L)
    (u : W) (hu : B u u=0) (hn : u ≠ 0) (hU : outer B u u ∈ L)
    {X : Module.End ℂ W} (hX : LinearMap.trace ℂ W X = 0) : X ∈ L := by
  classical
  obtain ⟨b,hb⟩ := exists_bilinear_orthonormal_basis B hB hinj
  let i : Fin (finrank ℂ W) := ⟨0,by omega⟩
  let j : Fin (finrank ℂ W) := ⟨1,by omega⟩
  let k : Fin (finrank ℂ W) := ⟨2,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have hik : i ≠ k := by intro h; have := congrArg Fin.val h; simp [i,k] at this
  have hjk : j ≠ k := by intro h; have := congrArg Fin.val h; simp [j,k] at this
  obtain ⟨b',r,hr,hb',hur⟩ := exists_bilinear_null_basis B b hb i j hij u hu hn
  let e := LinearMap.toMatrixAlgEquiv b'
  let LM := LieSubalgebra.map e.toAlgHom.toLieHom L
  have hs (a c) : skewUnit a c ∈ LM := by
    have he := wedge_basis_matrix B b' hb' a c
    exact ⟨wedgeLeft B (b' a) (b' c),hskew _ _,he⟩
  have hn' : nullRank i j ∈ LM := by
    have h : ((r:ℂ)*(r:ℂ)) • nullRank i j ∈ LM := by
      refine ⟨outer B u u,hU,?_⟩
      rw [hur]
      exact outer_null_basis_matrix B b' hb' i j r
    apply unsmul_mem _ h
    exact mul_ne_zero (by exact_mod_cast ne_of_gt hr) (by exact_mod_cast ne_of_gt hr)
  have htr : Matrix.trace (e X)=0 := by
    change Matrix.trace (LinearMap.toMatrix b' b' X)=0
    rw [← LinearMap.trace_eq_matrix_trace ℂ b' X]
    exact hX
  have hm := tracefree_mem_of_skews_and_null LM i j k hij hik hjk hs hn' htr
  obtain ⟨Y,hY,he⟩ := hm
  have hy : Y=X := e.injective he
  exact hy ▸ hY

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

namespace HarmonicCounterexample.ComplexAngular
open MvPolynomial Module
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma linearForm_single_coordinate (i : ι ⊕ ι) :
    linearForm (Pi.single i (1:ℂ)) = X i := by
  simp [linearForm,Pi.single_apply]

lemma coordinatePower_val (l : ℕ) (i : ι) :
    (coordinatePower l i : SplitPolynomial ι) = X (.inl i)^l := by
  change linearForm (Pi.single (Sum.inl i : ι⊕ι) (1:ℂ))^l = _
  rw [linearForm_single_coordinate]

lemma eval_coordinatePower (l : ℕ) (hl : 0 < l) (i j : ι) :
    MvPolynomial.eval (Pi.single (.inl j) (1:ℂ)) (coordinatePower l i : SplitPolynomial ι) =
      if i=j then 1 else 0 := by
  rw [coordinatePower_val,map_pow,eval_X]
  by_cases h : i=j <;> simp [h,hl.ne']

lemma coordinatePowers_independent (l : ℕ) (hl : 0 < l) :
    LinearIndependent ℂ (coordinatePower (ι := ι) l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun P : harmonicSpace ι l =>
    MvPolynomial.eval (Pi.single (.inl j) (1:ℂ)) P.1) hc
  simp only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,map_sum,
    MvPolynomial.smul_eval,eval_coordinatePower l hl,map_zero] at h
  simpa using h

lemma harmonicSpace_finrank_lower (l : ℕ) (hl : 0 < l) :
    Fintype.card ι ≤ finrank ℂ (harmonicSpace ι l) :=
  (coordinatePowers_independent l hl).fintype_card_le_finrank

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
open scoped BigOperators

namespace HarmonicCounterexample.Control
open Module MvPolynomial HarmonicCounterexample.ComplexAngular
attribute [local instance 100] LieRing.ofAssociativeRing

/-- One-block complex Lie saturation on the genuine harmonic polynomials in
sixteen Cartesian dimensions, for every degree l>=2. No abstract-irreducibility,
orbit-spanning, or desired Lie-equality assumption is used. -/
theorem harmonicAngularLie_has_specialLinear (l : ℕ) (hl : 2 ≤ l)
    {X : Module.End ℂ (harmonicSpace (Fin 8) l)}
    (hX : LinearMap.trace ℂ (harmonicSpace (Fin 8) l) X=0) :
    X ∈ harmonicAngularLie l := by
  have hl0 : 0 < l := by omega
  have hd := harmonicSpace_finrank_lower (ι := Fin 8) l hl0
  have hd' : 3 ≤ finrank ℂ (harmonicSpace (Fin 8) l) := by
    simp only [Fintype.card_fin] at hd
    omega
  let a : {a : (Fin 8⊕Fin 8) → ℂ | MvPolynomial.eval a (quadric (Fin 8))=0} :=
    ⟨Pi.single (.inl 0) 1,quadric_eval_single_inl 0⟩
  have hn : isotropicPower l a ≠ 0 := by
    exact (coordinatePowers_independent (ι := Fin 8) l hl0).ne_zero 0
  exact tracefree_mem_of_bilinear_wedges_null (harmonicAngularLie l)
    (roundPairing l) (roundPairing_symm l) (roundPairing_injective l) hd'
    (harmonicAngularLie_wedges l hl) (isotropicPower l a)
    (roundPairing_isotropicPower l hl0 a) hn (harmonicAngularLie_rankones l hl a) hX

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

namespace HarmonicCounterexample.Control
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {ι : Type*}

variable [Module ℝ V] [IsScalarTower ℝ ℂ V]
attribute [local instance 100] LieRing.ofAssociativeRing

lemma realEndConjugation_I (e : V ≃ₗ⋆[ℂ] V) (X : Module.End ℂ V) :
    realEndConjugation e (Complex.I • X) = -Complex.I • realEndConjugation e X := by
  change e.conj (Complex.I • X) = _
  rw [map_smulₛₗ]
  simp [realEndConjugation]

lemma realEndConjugation_lie (e : V ≃ₗ⋆[ℂ] V) (X Y : Module.End ℂ V) :
    realEndConjugation e ⁅X,Y⁆ = ⁅realEndConjugation e X,realEndConjugation e Y⁆ := by
  change e.conjRingEquiv (X*Y-Y*X) = _
  rw [map_sub,map_mul,map_mul]
  rfl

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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝕜 ι κ : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

lemma filterEntry_mem_submodule (L : Submodule 𝕜 (Matrix ι ι 𝕜))
    {d : ι → 𝕜} (hd : ∀ Y ∈ L, ⁅diagonal d,Y⁆ ∈ L) (p q i j : ι)
    {X : Matrix ι ι 𝕜} (hX : X ∈ L) : filterEntry d p q i j X ∈ L :=
  L.smul_mem _ (L.sub_mem (hd X hX) (L.smul_mem _ hX))

/-- Finite joint-eigenvalue interpolation isolates a genuine directed matrix
entry. Zeros of the input require no spectral separation. This is the precise
linear-algebra step used after the torus Fourier projection in the manuscript. -/
theorem isolate_entry_submodule (L : Submodule 𝕜 (Matrix ι ι 𝕜))
    (d : κ → ι → 𝕜) (hd : ∀ a Y, Y ∈ L → ⁅diagonal (d a),Y⁆ ∈ L)
    {X : Matrix ι ι 𝕜} (hX : X ∈ L) (p q : ι)
    (hsep : ∀ i j, (i,j) ≠ (p,q) → X i j ≠ 0 →
      ∃ a, d a p-d a q ≠ d a i-d a j) :
    single p q (X p q) ∈ L := by
  have construct (s : Finset (ι×ι)) (hs : (p,q) ∉ s) :
      ∃ Z : Matrix ι ι 𝕜, Z ∈ L ∧ Z p q = X p q ∧
        (∀ i j,X i j = 0 → Z i j = 0) ∧ (∀ r ∈ s,Z r.1 r.2 = 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨X,hX,rfl,fun _ _ h => h,by simp⟩
    | @insert r s hr ih =>
      obtain ⟨Z,hZ,ht,hz,hsz⟩ := ih (fun h => hs (Finset.mem_insert_of_mem h))
      by_cases hxr : X r.1 r.2 = 0
      · exact ⟨Z,hZ,ht,hz,fun z h => (Finset.mem_insert.1 h).elim
          (fun h => h ▸ hz r.1 r.2 hxr) (hsz z)⟩
      · obtain ⟨a,ha⟩ := hsep r.1 r.2 (by
          intro he; exact hs (he ▸ Finset.mem_insert_self r s)) hxr
        refine ⟨filterEntry (d a) p q r.1 r.2 Z,filterEntry_mem_submodule L (hd a) p q _ _ hZ,?_,?_,?_⟩
        · rw [filterEntry_apply,inv_mul_cancel₀ (sub_ne_zero.2 ha),one_mul,ht]
        · intro i j hij
          rw [filterEntry_apply,hz i j hij,mul_zero]
        · intro z hz'
          rcases Finset.mem_insert.1 hz' with rfl | hzs
          · rw [filterEntry_apply,sub_self,mul_zero,zero_mul]
          · rw [filterEntry_apply,hsz z hzs,mul_zero]
  obtain ⟨Z,hZ,ht,_,hz⟩ := construct (Finset.univ.erase (p,q)) (Finset.notMem_erase _ _)
  have he : Z = single p q (X p q) := by
    ext i j
    by_cases hij : (i,j) = (p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
      simpa using ht
    · have hs : single p q (X p q) i j = 0 :=
        Matrix.single_apply_of_ne p q (X p q) i j (fun h => hij (Prod.ext h.1.symm h.2.symm))
      exact (hz (i,j) (Finset.mem_erase.2 ⟨hij,Finset.mem_univ _⟩)).trans hs.symm
  exact he ▸ hZ

omit [Fintype ι] in
lemma normalize_entry_submodule (L : Submodule 𝕜 (Matrix ι ι 𝕜))
    {p q : ι} {a : 𝕜} (ha : a ≠ 0) (h : single p q a ∈ L) :
    single p q (1:𝕜) ∈ L := by
  have h' := L.smul_mem a⁻¹ h
  simpa only [smul_single,smul_eq_mul,inv_mul_cancel₀ ha] using h'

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
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma off_diagonal_weight_separation {p q i j : ι} (hpq : p ≠ q) (hne : (i,j) ≠ (p,q)) :
    ∃ a : ι,(Pi.single a (1:ℂ) : ι → ℂ) p-(Pi.single a (1:ℂ) : ι → ℂ) q ≠
      (Pi.single a (1:ℂ) : ι → ℂ) i-(Pi.single a (1:ℂ) : ι → ℂ) j := by
  by_contra hh
  push Not at hh
  have hi : i=p := by
    by_contra hi
    have he := hh p
    by_cases hj : j=p
    · norm_num [Pi.single_apply,hpq,hi,hj] at he
    · simp [hpq,hi,hj] at he
  subst i
  have hj : j=q := by
    by_contra hj
    have he := hh q
    simp [hpq.symm,hj] at he
  exact hne (Prod.ext rfl hj)

lemma ideal_offdiagonal_unit (I : Submodule ℂ (Matrix ι ι ℂ))
    (hinv : ∀ (d : ι → ℂ) (X : Matrix ι ι ℂ),X ∈ I → ⁅diagonal d,X⁆ ∈ I)
    {X : Matrix ι ι ℂ} (hX : X ∈ I) {p q : ι} (hpq : p ≠ q) (hx : X p q ≠ 0) :
    single p q (1:ℂ) ∈ I := by
  apply normalize_entry_submodule I hx
  exact isolate_entry_submodule I (fun a => Pi.single a (1:ℂ))
    (fun a => hinv _) hX p q (fun _ _ h _ => off_diagonal_weight_separation hpq h)

lemma trace_single_offdiagonal (i j : ι) (hij : i ≠ j) :
    (single i j (1:ℂ)).trace = 0 := Matrix.trace_single_eq_of_ne i j 1 hij

lemma central_scalar_lie_zero (c : ℂ) (X : Matrix ι ι ℂ) : ⁅c • (1 : Matrix ι ι ℂ),X⁆ = 0 := by
  simp [Ring.lie_def]

lemma ideal_diagonal_invariant [Nonempty ι] (I : Submodule ℂ (Matrix ι ι ℂ))
    (hinv : ∀ (A X : Matrix ι ι ℂ),A.trace=0 → X ∈ I → ⁅A,X⁆ ∈ I) :
    ∀ (d : ι → ℂ) (X : Matrix ι ι ℂ),X ∈ I → ⁅diagonal d,X⁆ ∈ I := by
  intro d X hX
  let A := diagonal d - ((∑ i,d i)/(Fintype.card ι:ℂ)) • (1 : Matrix ι ι ℂ)
  have hn : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hA : A.trace=0 := by
    simp only [A,trace_sub,trace_diagonal,trace_smul,trace_one,smul_eq_mul]
    rw [div_mul_cancel₀ _ hn,sub_self]
  have h := hinv A X hA hX
  simpa only [A,sub_lie,central_scalar_lie_zero,sub_zero] using h

lemma single_lie_single_complex (i j k m : ι) :
    ⁅single i j (1:ℂ),single k m (1:ℂ)⁆ =
      (if j=k then single i m (1:ℂ) else 0)-(if m=i then single k j (1:ℂ) else 0) := by
  rw [Ring.lie_def]
  by_cases h : j=k <;> by_cases h' : m=i
  · subst k; subst m; simp [single_mul_single_same]
  · subst k; simp [h',single_mul_single_same,single_mul_single_of_ne (1:ℂ) j m i h' (1:ℂ)]
  · subst m; simp [h,single_mul_single_same,single_mul_single_of_ne (1:ℂ) i j k h (1:ℂ)]
  · simp [h,h',single_mul_single_of_ne (1:ℂ) i j k h (1:ℂ),
      single_mul_single_of_ne (1:ℂ) k m i h' (1:ℂ)]

lemma ideal_unit_all_units (I : Submodule ℂ (Matrix ι ι ℂ))
    (hinv : ∀ (A X : Matrix ι ι ℂ),A.trace=0 → X ∈ I → ⁅A,X⁆ ∈ I)
    {p q : ι} (hpq : p ≠ q) (hp : single p q (1:ℂ) ∈ I) :
    ∀ i j,i ≠ j → single i j (1:ℂ) ∈ I := by
  have hd : single q q (1:ℂ)-single p p (1:ℂ) ∈ I := by
    have h := hinv (single q p (1:ℂ)) (single p q (1:ℂ)) (trace_single_offdiagonal _ _ hpq.symm) hp
    simpa only [single_lie_single_complex,ite_true, if_true] using h
  have hrow (j : ι) (hj : p ≠ j) : single p j (1:ℂ) ∈ I := by
    have h := hinv (single p j (1:ℂ)) _ (trace_single_offdiagonal _ _ hj) hd
    have he : ⁅single p j (1:ℂ),single q q (1:ℂ)-single p p (1:ℂ)⁆ =
        (if j=q then (2:ℂ) else 1) • single p j (1:ℂ) := by
      simp only [lie_sub,single_lie_single_complex]
      by_cases hjq : j=q
      · subst j; simp only [hpq.symm,ite_true, if_true,ite_false, if_false,sub_zero,zero_sub,sub_neg_eq_add,two_smul]
      · simp [hjq,(Ne.symm hj),hpq.symm]
    rw [he] at h
    have hc : (if j=q then (2:ℂ) else 1) ≠ 0 := by split_ifs <;> norm_num
    have hs := I.smul_mem (if j=q then (2:ℂ) else 1)⁻¹ h
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hs
  have hcol (i : ι) (hi : i ≠ p) : single i p (1:ℂ) ∈ I := by
    have h := hinv (single i p (1:ℂ)) _ (trace_single_offdiagonal _ _ hi) hd
    have he : ⁅single i p (1:ℂ),single q q (1:ℂ)-single p p (1:ℂ)⁆ =
        (if i=q then (-2:ℂ) else -1) • single i p (1:ℂ) := by
      simp only [lie_sub,single_lie_single_complex]
      by_cases hiq : i=q
      · subst i; simp only [hpq,ite_true, if_true,ite_false, if_false,sub_zero,zero_sub,neg_smul,two_smul]; abel
      · simp [hiq,(Ne.symm hiq),(Ne.symm hi),hpq]
    rw [he] at h
    have hc : (if i=q then (-2:ℂ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hs := I.smul_mem (if i=q then (-2:ℂ) else -1)⁻¹ h
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hs
  intro i j hij
  by_cases hip : i=p
  · subst i; exact hrow j hij
  by_cases hjp : j=p
  · subst j; exact hcol i hij
  have h := hinv (single i p (1:ℂ)) _ (trace_single_offdiagonal _ _ hip) (hrow j (Ne.symm hjp))
  simpa [single_lie_single_complex,hij.symm] using h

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
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma nonzero_tracefree_has_diagonal_difference {X : Matrix ι ι ℂ}
    (hX : X ≠ 0) (ht : X.trace=0) (hoff : ∀ i j,i ≠ j → X i j=0) :
    ∃ p q,X p p ≠ X q q := by
  by_contra hh
  push Not at hh
  let p := Classical.arbitrary ι
  have he : X = X p p • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [hh i p]
    · simp [hoff i j hij,hij]
  have hp : X p p=0 := by
    rw [he,trace_smul,trace_one] at ht
    simp only [smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Fintype.card_ne_zero)
  exact hX (by rw [he,hp,zero_smul])

lemma ideal_has_unit (I : Submodule ℂ (Matrix ι ι ℂ))
    (hinv : ∀ (A X : Matrix ι ι ℂ),A.trace=0 → X ∈ I → ⁅A,X⁆ ∈ I)
    {X : Matrix ι ι ℂ} (hX : X ∈ I) (hne : X ≠ 0) (ht : X.trace=0) :
    ∃ p q,p ≠ q ∧ single p q (1:ℂ) ∈ I := by
  by_cases hoff : ∃ p q,p ≠ q ∧ X p q ≠ 0
  · obtain ⟨p,q,hpq,hx⟩ := hoff
    exact ⟨p,q,hpq,ideal_offdiagonal_unit I (ideal_diagonal_invariant I hinv) hX hpq hx⟩
  · push Not at hoff
    obtain ⟨p,q,hpq⟩ := nonzero_tracefree_has_diagonal_difference hne ht hoff
    have hpq' : p ≠ q := fun h => hpq (h ▸ rfl)
    have hY := hinv (single p q 1) X (trace_single_offdiagonal _ _ hpq') hX
    have hy : ⁅single p q (1:ℂ),X⁆ p q = X q q-X p p := by
      simp [Ring.lie_def,Matrix.mul_apply,Matrix.single_apply]
    exact ⟨p,q,hpq',ideal_offdiagonal_unit I (ideal_diagonal_invariant I hinv) hY hpq'
      (by rw [hy]; exact sub_ne_zero.2 hpq.symm)⟩

omit [Nonempty ι] in
lemma tracefree_mem_submodule_of_units (I : Submodule ℂ (Matrix ι ι ℂ)) (a : ι)
    (hoff : ∀ i j,i ≠ j → single i j (1:ℂ) ∈ I)
    (hdiag : ∀ i,single i i (1:ℂ)-single a a 1 ∈ I)
    {X : Matrix ι ι ℂ} (hX : X.trace=0) : X ∈ I := by
  have hm : (∑ i : ι,∑ j : ι,
      (single i j (X i j)-(if i=j then single a a (X i i) else 0))) ∈ I := by
    apply I.sum_mem; intro i _
    apply I.sum_mem; intro j _
    by_cases hij : i=j
    · subst j
      simpa only [ite_true, if_true,smul_sub,smul_single,smul_eq_mul,mul_one]
        using I.smul_mem (X i i) (hdiag i)
    · simpa only [hij,ite_false, if_false,sub_zero,smul_single,smul_eq_mul,mul_one]
        using I.smul_mem (X i j) (hoff i j hij)
  have he : (∑ i : ι,∑ j : ι,
      (single i j (X i j)-(if i=j then single a a (X i i) else 0))) = X := by
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
    rw [← Matrix.matrix_eq_sum_single X]
    have hz : (∑ i : ι,single a a (X i i)) = 0 := by
      have hr (i : ι) : single a a (X i i) = X i i • single a a (1:ℂ) := by simp
      simp only [hr,← Finset.sum_smul]
      change trace X • single a a (1:ℂ) = 0
      rw [hX,zero_smul]
    rw [hz,sub_zero]
  exact he ▸ hm

/-- Simplicity, proved entry by entry: every subspace invariant under all
special-linear brackets and containing a nonzero trace-zero matrix contains
all trace-zero matrices. -/
theorem specialLinear_ideal_saturation (I : Submodule ℂ (Matrix ι ι ℂ))
    (hinv : ∀ (A X : Matrix ι ι ℂ),A.trace=0 → X ∈ I → ⁅A,X⁆ ∈ I)
    {X : Matrix ι ι ℂ} (hX : X ∈ I) (hne : X ≠ 0) (ht : X.trace=0)
    {Y : Matrix ι ι ℂ} (hY : Y.trace=0) : Y ∈ I := by
  obtain ⟨p,q,hpq,hp⟩ := ideal_has_unit I hinv hX hne ht
  have hoff := ideal_unit_all_units I hinv hpq hp
  apply tracefree_mem_submodule_of_units I p hoff _ hY
  intro i
  by_cases hi : i=p
  · subst i; simpa only [sub_self] using I.zero_mem
  have h := hinv (single i p 1) _ (trace_single_offdiagonal _ _ hi) (hoff p i (Ne.symm hi))
  simpa only [single_lie_single_complex,ite_true, if_true] using h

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
open Matrix LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]



theorem specialLinear_isSimple (hn : 1 < Fintype.card ι) :
    LieAlgebra.IsSimple ℂ (SpecialLinear.sl ι ℂ) := by
  refine ⟨?_, SpecialLinear.sl_non_abelian ι ℂ hn⟩
  intro I
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  have hx : ∃ X : SpecialLinear.sl ι ℂ, X ∈ I ∧ X ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hI ((LieSubmodule.eq_bot_iff I).2 hh)
  obtain ⟨X,hX,hne⟩ := hx
  let J := I.toSubmodule.map (SpecialLinear.sl ι ℂ).toSubmodule.subtype
  have hJ : ∀ (A B : Matrix ι ι ℂ),A.trace=0 → B ∈ J → ⁅A,B⁆ ∈ J := by
    intro A B hA hB
    obtain ⟨b,hb,rfl⟩ := hB
    let a : SpecialLinear.sl ι ℂ := ⟨A,hA⟩
    exact ⟨⁅a,b⁆,I.lie_mem hb,rfl⟩
  apply top_unique
  intro Y _
  have hxJ : (X : Matrix ι ι ℂ) ∈ J := ⟨X,hX,rfl⟩
  have hx0 : (X : Matrix ι ι ℂ) ≠ 0 := fun h => hne (Subtype.ext h)
  have hy := specialLinear_ideal_saturation J hJ hxJ hx0 X.property Y.property
  obtain ⟨y,hy,he⟩ := hy
  have he' : y=Y := Subtype.ext he
  exact he' ▸ hy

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
open Matrix LieAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma specialLinear_finrank_add_one :
    finrank ℂ (SpecialLinear.sl ι ℂ)+1=(Fintype.card ι)^2 := by
  let f := Matrix.traceLinearMap ι ℂ ℂ
  have hf : f ≠ 0 := by
    intro hh
    let i := Classical.arbitrary ι
    have he := congrArg (fun g : Matrix ι ι ℂ →ₗ[ℂ] ℂ => g (Matrix.single i i 1)) hh
    simp [f] at he
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change finrank ℂ (SpecialLinear.sl ι ℂ)+1=finrank ℂ (Matrix ι ι ℂ) at h
  simpa only [Module.finrank_matrix,Module.finrank_self,mul_one,pow_two] using h

lemma specialLinear_not_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (hne : Fintype.card ι ≠ Fintype.card κ) :
    ¬ Nonempty (SpecialLinear.sl ι ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl κ ℂ) := by
  rintro ⟨e⟩
  have hi := specialLinear_finrank_add_one (ι:=ι)
  have hk := specialLinear_finrank_add_one (ι:=κ)
  have h := e.toLinearEquiv.finrank_eq
  apply hne
  nlinarith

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
variable {𝕜 A B : Type*} [Field 𝕜] [LieRing A] [LieAlgebra 𝕜 A]
  [LieRing B] [LieAlgebra 𝕜 B]

/-- Goursat's argument for simple, nonisomorphic Lie factors. -/
theorem simple_subdirect_eq_top [LieAlgebra.IsSimple 𝕜 A] [LieAlgebra.IsSimple 𝕜 B]
    (hne : ¬ Nonempty (A ≃ₗ⁅𝕜⁆ B)) (S : LieSubalgebra 𝕜 (A × B))
    (hA : ∀ a : A, ∃ b : B, (a,b) ∈ S)
    (hB : ∀ b : B, ∃ a : A, (a,b) ∈ S) : S = ⊤ := by
  let V := verticalIdeal S hB
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top V with hv | hv
  · let p : S →ₗ⁅𝕜⁆ A := (LieHom.fst 𝕜 A B).comp S.incl
    let q : S →ₗ⁅𝕜⁆ B := (LieHom.snd 𝕜 A B).comp S.incl
    have hpS : Function.Surjective p := by
      intro a
      obtain ⟨b,hb⟩ := hA a
      exact ⟨⟨(a,b),hb⟩,rfl⟩
    have hpI : Function.Injective p := by
      intro x y hxy
      apply Subtype.ext
      apply Prod.ext hxy
      have hd : (x : A×B).2-(y : A×B).2 ∈ V := by
        change (0,(x : A×B).2-(y : A×B).2) ∈ S
        have hd := S.sub_mem x.property y.property
        have hzero : (x : A×B).1-(y : A×B).1=0 := sub_eq_zero.2 hxy
        change ((x : A×B).1-(y : A×B).1,(x : A×B).2-(y : A×B).2) ∈ S at hd
        rwa [hzero] at hd
      rw [hv] at hd
      exact sub_eq_zero.1 hd
    let e : S ≃ₗ⁅𝕜⁆ A := LieEquiv.ofBijective p ⟨hpI,hpS⟩
    let f : A →ₗ⁅𝕜⁆ B := q.comp e.symm.toLieHom
    have hfS : Function.Surjective f := by
      intro b
      obtain ⟨a,ha⟩ := hB b
      refine ⟨e ⟨(a,b),ha⟩,?_⟩
      simp [f,q]
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top f.ker with hk | hk
    · exact False.elim (hne ⟨LieEquiv.ofBijective f ⟨f.ker_eq_bot.1 hk,hfS⟩⟩)
    · have hb0 (b : B) : b=0 := by
        obtain ⟨a,rfl⟩ := hfS b
        apply LieHom.mem_ker.1
        rw [hk]
        trivial
      exact False.elim (LieAlgebra.IsSimple.non_abelian (R:=𝕜) (L:=B)
        ⟨fun x y => hb0 ⁅x,y⁆⟩)
  · apply top_unique
    intro x _
    obtain ⟨b,hb⟩ := hA x.1
    have hvx : (0,x.2-b) ∈ S := by
      change x.2-b ∈ V
      rw [hv]
      trivial
    have hh := S.add_mem hb hvx
    simpa using hh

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
variable {𝕜 ι : Type*} {L : ι → Type*} [Field 𝕜]
  [∀ i,LieRing (L i)] [∀ i,LieAlgebra 𝕜 (L i)]
  [∀ i,LieAlgebra.IsSimple 𝕜 (L i)]

/-- Simple nonisomorphic factors cannot be diagonally coupled: every subdirect
product is the whole product. The finite-coordinate proof also explains why
pairwise surjectivity suffices for these nonabelian factors. -/
theorem simple_pi_subdirect_eq_top [Fintype ι] [DecidableEq ι]
    (hne : ∀ i j,i ≠ j → ¬ Nonempty (L i ≃ₗ⁅𝕜⁆ L j))
    (S : LieSubalgebra 𝕜 (∀ j,L j))
    (hS : ∀ i (x : L i),∃ v ∈ S,v i=x) : S=⊤ := by
  have hpair (i j : ι) (hij : i ≠ j) :
      ∀ x : L i,∃ v ∈ S,v i=x ∧ v j=0 := by
    let f := (liePiEval (𝕜:=𝕜) (L:=L) i).prod (liePiEval j)
    let T := S.map f
    have hT : T=⊤ := by
      apply simple_subdirect_eq_top (hne i j hij)
      · intro x
        obtain ⟨v,hv,hvi⟩ := hS i x
        exact ⟨v j,v,hv,Prod.ext hvi rfl⟩
      · intro y
        obtain ⟨v,hv,hvj⟩ := hS j y
        exact ⟨v i,v,hv,Prod.ext rfl hvj⟩
    intro x
    have hx : (x,0) ∈ T := by rw [hT]; trivial
    obtain ⟨v,hv,he⟩ := hx
    exact ⟨v,hv,congrArg Prod.fst he,congrArg Prod.snd he⟩
  have hzeros (i : ι) (t : Finset ι) (hi : i ∉ t) :
      zeroCoordinatesIdeal S hS i t=⊤ := by
    induction t using Finset.induction_on with
    | empty =>
      apply top_unique
      intro x _
      obtain ⟨v,hv,hvi⟩ := hS i x
      exact ⟨v,hv,hvi,by simp⟩
    | @insert j t hj ih =>
      have hij : i ≠ j := fun he => hi (by simp [he])
      have hit : i ∉ t := fun he => hi (Finset.mem_insert_of_mem he)
      have ht := ih hit
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (zeroCoordinatesIdeal S hS i (insert j t)) with hh | hh
      · exfalso
        apply LieAlgebra.IsSimple.non_abelian (R:=𝕜) (L:=L i)
        constructor
        intro x y
        have hx : x ∈ zeroCoordinatesIdeal S hS i t := by rw [ht]; trivial
        obtain ⟨v,hv,hvi,hvt⟩ := hx
        obtain ⟨w,hw,hwi,hwj⟩ := hpair i j hij y
        have he : ⁅x,y⁆ ∈ zeroCoordinatesIdeal S hS i (insert j t) := by
          refine ⟨⁅v,w⁆,S.lie_mem hv hw,by simp [hvi,hwi],?_⟩
          intro k hk
          rcases Finset.mem_insert.1 hk with rfl | hkt
          · simp [hwj]
          · simp [hvt k hkt]
        rwa [hh] at he
      · exact hh
  apply top_unique
  intro x _
  have hlift (i : ι) : ∃ v ∈ S,v i=x i ∧ ∀ j,j ≠ i → v j=0 := by
    have hz : x i ∈ zeroCoordinatesIdeal S hS i (Finset.univ.erase i) := by
      rw [hzeros i _ (Finset.notMem_erase _ _)]; trivial
    obtain ⟨v,hv,hvi,hvt⟩ := hz
    exact ⟨v,hv,hvi,fun j hji => hvt j (Finset.mem_erase.2 ⟨hji,Finset.mem_univ _⟩)⟩
  choose v hv hvi hvz using hlift
  have hm := S.sum_mem (t:=Finset.univ) (fun i _ => hv i)
  have he : ∑ i,v i=x := by
    funext j
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · exact hvi j
    · intro b _ hbj
      exact hvz b j (Ne.symm hbj)
    · simp
  exact he ▸ hm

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
variable {𝕜 ι κ : Type*} {L : ι → Type*} [Field 𝕜]
  [∀ i,LieRing (L i)] [∀ i,LieAlgebra 𝕜 (L i)]
  [∀ i,LieAlgebra.IsSimple 𝕜 (L i)] [Fintype ι] [DecidableEq ι]

/-- The same control parameter acts on all blocks. No independent block
controls are smuggled into the simultaneous generating set. -/
theorem simultaneous_simple_generation (g : κ → ∀ i,L i)
    (hne : ∀ i j,i ≠ j → ¬ Nonempty (L i ≃ₗ⁅𝕜⁆ L j))
    (hblocks : ∀ i,LieSubalgebra.lieSpan 𝕜 (L i) (Set.range fun k => g k i)=⊤) :
    LieSubalgebra.lieSpan 𝕜 (∀ i,L i) (Set.range g)=⊤ := by
  apply simple_pi_subdirect_eq_top hne
  intro i x
  have hi : x ∈ (LieSubalgebra.lieSpan 𝕜 (∀ i,L i) (Set.range g)).map (liePiEval i) := by
    rw [LieSubalgebra.map_lieSpan,← Set.range_comp']
    change x ∈ LieSubalgebra.lieSpan 𝕜 (L i) (Set.range fun k => g k i)
    rw [hblocks i]
    trivial
  obtain ⟨v,hv,he⟩ := hi
  exact ⟨v,hv,he⟩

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

lemma endSLMatrixHom_tracefree_preimage (b : Basis ι ℂ V) (A : SpecialLinear.sl ι ℂ) :
    ∃ X : Module.End ℂ V, LinearMap.trace ℂ V X=0 ∧ endSLMatrixHom b X=A := by
  refine ⟨Matrix.toLin b b A,?_,?_⟩
  · exact (Matrix.trace_toLin_eq A.val b).trans A.property
  · apply Subtype.ext
    rw [endSLMatrixHom_val,traceFreeEnd_eq_self ((Matrix.trace_toLin_eq A.val b).trans A.property)]
    exact LinearMap.toMatrix_toLin b b A.val

/-- Coordinate transport of a proved one-block trace-free generation result. -/
theorem endSLMatrix_span_top {κ : Type*} (b : Basis ι ℂ V) (g : κ → Module.End ℂ V)
    (hg : ∀ X,LinearMap.trace ℂ V X=0 → X ∈ LieSubalgebra.lieSpan ℂ _ (Set.range g)) :
    LieSubalgebra.lieSpan ℂ (SpecialLinear.sl ι ℂ) (Set.range (fun k => endSLMatrixHom b (g k)))=⊤ := by
  let f := endSLMatrixHom b
  have he : (LieSubalgebra.lieSpan ℂ _ (Set.range g)).map f =
      LieSubalgebra.lieSpan ℂ _ (Set.range fun k => endSLMatrixHom b (g k)) := by
    rw [LieSubalgebra.map_lieSpan]
    congr 1
    exact (Set.range_comp' _ _).symm
  rw [← he]
  apply top_unique
  intro A _
  obtain ⟨X,hX,hA⟩ := endSLMatrixHom_tracefree_preimage b A
  exact ⟨X,hg X hX,hA⟩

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
open Module

lemma harmonicSpace_finrank_strictMono :
    StrictMono (fun l : ℕ => finrank ℂ (harmonicSpace (Fin 8) (l+2))) := by
  apply strictMono_nat_of_lt_succ
  intro l
  rw [harmonicSpace_finrank_sixteen,harmonicSpace_finrank_sixteen]
  have h1 := Nat.choose_succ_succ (l+16) 13
  have h2 := Nat.choose_succ_succ (l+15) 13
  have hp := Nat.choose_pos (show 13 ≤ l+16 from by omega)
  norm_num only [Nat.succ_eq_add_one,Nat.add_assoc] at h1 h2 ⊢
  omega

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
open scoped BigOperators
open Matrix

namespace HarmonicCounterexample.Control
variable {𝕜 V κ : Type*} [Field 𝕜] [LieRing V] [LieAlgebra 𝕜 V]

lemma lieSpan_range_smul (g : κ → V) (c : 𝕜) (hc : c ≠ 0) :
    LieSubalgebra.lieSpan 𝕜 V (Set.range (fun k => c • g k)) =
      LieSubalgebra.lieSpan 𝕜 V (Set.range g) := by
  apply le_antisymm
  · apply LieSubalgebra.lieSpan_le.2
    rintro _ ⟨k,rfl⟩
    exact LieSubalgebra.smul_mem _ c (LieSubalgebra.subset_lieSpan ⟨k,rfl⟩)
  · apply LieSubalgebra.lieSpan_le.2
    rintro _ ⟨k,rfl⟩
    have h := (LieSubalgebra.lieSpan 𝕜 V (Set.range (fun k => c • g k))).smul_mem c⁻¹
      (LieSubalgebra.subset_lieSpan (Set.mem_range_self k))
    change g k ∈ LieSubalgebra.lieSpan 𝕜 V (Set.range (fun k => c • g k))
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h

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
open Module LieAlgebra HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

instance harmonicIndex_nonempty (l : ℕ) :
    Nonempty (Fin (finrank ℂ (harmonicSpace (Fin 8) (l+2)))) := by
  have h := harmonicSpace_finrank_lower (ι:=Fin 8) (l+2) (by omega)
  simp only [Fintype.card_fin] at h
  exact Fin.pos_iff_nonempty.1 (by omega)

lemma harmonicIndex_card_gt_one (l : ℕ) :
    1 < Fintype.card (Fin (finrank ℂ (harmonicSpace (Fin 8) (l+2)))) := by
  have h := harmonicSpace_finrank_lower (ι:=Fin 8) (l+2) (by omega)
  simp only [Fintype.card_fin] at h ⊢
  omega

instance harmonicSL_simple (l : ℕ) : LieAlgebra.IsSimple ℂ (harmonicSL l) :=
  specialLinear_isSimple (harmonicIndex_card_gt_one l)

lemma harmonicSL_not_equiv {l j : ℕ} (h : l ≠ j) :
    ¬ Nonempty (harmonicSL l ≃ₗ⁅ℂ⁆ harmonicSL j) := by
  apply specialLinear_not_equiv
  simp only [Fintype.card_fin]
  exact fun he => h (harmonicSpace_finrank_strictMono.injective he)

lemma harmonicControlMatrix_span_top (l : ℕ) (c : ℂ) (hc : c ≠ 0) :
    LieSubalgebra.lieSpan ℂ (harmonicSL l) (Set.range (harmonicControlMatrix l c))=⊤ := by
  apply endSLMatrix_span_top
  intro X hX
  rw [lieSpan_range_smul _ c hc]
  exact harmonicAngularLie_has_specialLinear (l+2) (by omega) hX

/-- Simultaneous complex special-linear controllability of all active degrees
2,...,L+1 in n=16, with arbitrary nonzero degree weights. Each generator uses
ONE genuine real orthogonal complex structure shared by ALL degrees. -/
theorem harmonic_simultaneous_complex_control (L : ℕ) (c : Fin L → ℂ)
    (hc : ∀ l,c l ≠ 0) :
    LieSubalgebra.lieSpan ℂ (∀ l : Fin L,harmonicSL l.val)
      (Set.range (fun J : ComplexStructure (Fin 8 ⊕ Fin 8) =>
        fun l : Fin L => harmonicControlMatrix l.val (c l) J))=⊤ := by
  apply simultaneous_simple_generation
  · intro i j hij
    exact harmonicSL_not_equiv (fun he => hij (Fin.ext he))
  · intro i
    exact harmonicControlMatrix_span_top i.val (c i) (hc i)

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
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type*} {V : ι → Type*} [∀ i,AddCommGroup (V i)]
  [∀ i,Module ℂ (V i)] [∀ i,FiniteDimensional ℂ (V i)] [∀ i,Nontrivial (V i)]

lemma endSLTupleHom_injective_on_tracefree {X Y : ∀ i,Module.End ℂ (V i)}
    (hX : X ∈ traceFreeTuple) (hY : Y ∈ traceFreeTuple)
    (he : endSLTupleHom X=endSLTupleHom Y) : X=Y := by
  funext i
  have hi := congrArg (fun Z => (Z i).val) he
  change LinearMap.toMatrix _ _ (traceFreeEnd (X i)) =
    LinearMap.toMatrix _ _ (traceFreeEnd (Y i)) at hi
  rw [traceFreeEnd_eq_self (hX i),traceFreeEnd_eq_self (hY i)] at hi
  exact (LinearMap.toMatrix _ _).injective hi

lemma tuple_tracefree_span_of_matrix_full {κ : Type*} (g : κ → ∀ i,Module.End ℂ (V i))
    (hg : ∀ k,g k ∈ traceFreeTuple)
    (hfull : LieSubalgebra.lieSpan ℂ _ (Set.range (fun k => endSLTupleHom (g k)))=⊤)
    {X : ∀ i,Module.End ℂ (V i)} (hX : X ∈ traceFreeTuple) :
    X ∈ LieSubalgebra.lieSpan ℂ (∀ i,Module.End ℂ (V i)) (Set.range g) := by
  let S := LieSubalgebra.lieSpan ℂ (∀ i,Module.End ℂ (V i)) (Set.range g)
  have hS : S ≤ traceFreeTuple := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨k,rfl⟩; exact hg k)
  have hi : endSLTupleHom X ∈ S.map endSLTupleHom := by
    change endSLTupleHom X ∈ (LieSubalgebra.lieSpan ℂ _ (Set.range g)).map endSLTupleHom
    rw [LieSubalgebra.map_lieSpan,← Set.range_comp',hfull]
    trivial
  obtain ⟨Y,hY,he⟩ := hi
  have he' := endSLTupleHom_injective_on_tracefree (hS hY) hX he
  exact he' ▸ hY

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

namespace HarmonicCounterexample.Control.VectorRealDescent
variable {A : Type*} [LieRing A] [LieAlgebra ℂ A] [LieAlgebra ℝ A] [IsScalarTower ℝ ℂ A]

lemma subset_complexLieEnvelope (L : LieSubalgebra ℝ A) {x : A} (hx : x ∈ L) :
    x ∈ complexLieEnvelope L := ⟨x,hx,0,L.zero_mem,by simp⟩

lemma lieSpan_complex_decomposition (s : Set A) {x : A}
    (hx : x ∈ LieSubalgebra.lieSpan ℂ A s) :
    ∃ a ∈ LieSubalgebra.lieSpan ℝ A s,∃ b ∈ LieSubalgebra.lieSpan ℝ A s,
      x=a+Complex.I • b := by
  apply (LieSubalgebra.lieSpan_le.2 (show s ⊆ complexLieEnvelope (LieSubalgebra.lieSpan ℝ A s) from ?_)) hx
  intro y hy
  exact subset_complexLieEnvelope _ (LieSubalgebra.subset_lieSpan hy)

/-- Faithful real descent. A conjugation-fixed element of a complex generated
Lie algebra is already in the real generated algebra, provided all generators
are fixed by the same actual algebra conjugation. -/
theorem real_lieSpan_of_complex (s : Set A)
    (τ : A →ₗ[ℝ] A)
    (hτI : ∀ x,τ (Complex.I • x) = -Complex.I • τ x)
    (hτlie : ∀ x y,τ ⁅x,y⁆ = ⁅τ x,τ y⁆)
    (hs : ∀ x ∈ s,τ x=x) {x : A}
    (hx : x ∈ LieSubalgebra.lieSpan ℂ A s) (hτx : τ x=x) :
    x ∈ LieSubalgebra.lieSpan ℝ A s := by
  let F : LieSubalgebra ℝ A :=
    { (LinearMap.ker (τ-LinearMap.id)) with
      lie_mem' := by
        intro u v hu hv
        have hu' : τ u=u := sub_eq_zero.1 hu
        have hv' : τ v=v := sub_eq_zero.1 hv
        change τ ⁅u,v⁆-⁅u,v⁆=0
        rw [hτlie,hu',hv',sub_self] }
  have hF : LieSubalgebra.lieSpan ℝ A s ≤ F := by
    apply LieSubalgebra.lieSpan_le.2
    intro y hy
    change τ y-y=0
    rw [hs y hy,sub_self]
  obtain ⟨a,ha,b,hb,he⟩ := lieSpan_complex_decomposition s hx
  have hτa : τ a=a := sub_eq_zero.1 (hF ha)
  have hτb : τ b=b := sub_eq_zero.1 (hF hb)
  have he' := congrArg τ he
  rw [map_add,hτI,hτa,hτb,hτx] at he'
  have hz : Complex.I • b = 0 := by
    have hh : (2:ℝ) • (Complex.I • b)=0 := by
      rw [two_smul]
      rw [neg_smul] at he'
      exact eq_neg_iff_add_eq_zero.1 (add_left_cancel (he.symm.trans he'))
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  rw [hz,add_zero] at he
  exact he ▸ ha

end HarmonicCounterexample.Control.VectorRealDescent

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
open Module HarmonicCounterexample.ComplexAngular HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

lemma harmonicTupleGenerator_tracefree (L : ℕ) (c : Fin L → ℂ)
    (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    harmonicTupleGenerator L c J ∈ traceFreeTuple := by
  intro l
  change LinearMap.trace ℂ _ (c l • traceFreeEnd _) = 0
  rw [map_smul,trace_traceFreeEnd,smul_zero]

theorem harmonic_simultaneous_complex_end (L : ℕ) (c : Fin L → ℂ)
    (hc : ∀ l,c l ≠ 0)
    {X : ∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2))}
    (hX : ∀ l,LinearMap.trace ℂ _ (X l)=0) :
    X ∈ LieSubalgebra.lieSpan ℂ _ (Set.range (harmonicTupleGenerator L c)) := by
  apply tuple_tracefree_span_of_matrix_full _ (harmonicTupleGenerator_tracefree L c)
  · exact harmonic_simultaneous_complex_control L c hc
  · exact hX

lemma harmonicTupleConjugation_I (L : ℕ)
    (Y : ∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2))) :
    harmonicTupleConjugation L (Complex.I • Y) = -Complex.I • harmonicTupleConjugation L Y := by
  funext l
  exact realEndConjugation_I _ _

lemma harmonicTupleConjugation_lie (L : ℕ)
    (Y Z : ∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2))) :
    harmonicTupleConjugation L ⁅Y,Z⁆ = ⁅harmonicTupleConjugation L Y,harmonicTupleConjugation L Z⁆ := by
  funext l
  exact realEndConjugation_lie _ _ _

lemma harmonicTupleGenerator_real (L : ℕ) (c : Fin L → ℝ)
    (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    harmonicTupleConjugation L (harmonicTupleGenerator L (fun l => (c l:ℂ)) J) =
      harmonicTupleGenerator L (fun l => (c l:ℂ)) J := by
  funext l
  exact harmonic_weighted_generator_real (l.val+2) (c l) J

/-- Actual simultaneous REAL controllability in every finite set of degrees
2,...,L+1, preserving the source's degree-dependent nonzero real weights.
The real structure is Cartesian coefficient conjugation in split coordinates;
no independent block controls or extra algebra-saturation hypotheses occur. -/
theorem harmonic_simultaneous_real_end (L : ℕ) (c : Fin L → ℝ)
    (hc : ∀ l,c l ≠ 0)
    {X : ∀ l : Fin L,Module.End ℂ (harmonicSpace (Fin 8) (l.val+2))}
    (hX : ∀ l,LinearMap.trace ℂ _ (X l)=0)
    (hr : ∀ l,(spaceRealConjugation (l.val+2)).conj (X l)=X l) :
    X ∈ LieSubalgebra.lieSpan ℝ _
      (Set.range (harmonicTupleGenerator L (fun l => (c l:ℂ)))) := by
  have hcomplex := harmonic_simultaneous_complex_end L (fun l => (c l:ℂ))
    (fun l => Complex.ofReal_ne_zero.mpr (hc l)) hX
  exact VectorRealDescent.real_lieSpan_of_complex _ (harmonicTupleConjugation L)
    (harmonicTupleConjugation_I L) (harmonicTupleConjugation_lie L)
    (by rintro _ ⟨J,rfl⟩; exact harmonicTupleGenerator_real L c J) hcomplex (funext hr)

end HarmonicCounterexample.Control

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
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [StarAddMonoid V] [StarModule ℂ V]

lemma complexify_star (T : Module.End ℝ (selfAdjoint V)) (x : V) :
    complexify T (star x)=star (complexify T x) := by
  have hr : realPart (star x)=realPart x := by
    apply Subtype.ext
    simp only [realPart_apply_coe,star_star]
    rw [add_comm]
  have hi : imaginaryPart (star x)= -imaginaryPart x := by
    apply Subtype.ext
    simp only [imaginaryPart_apply_coe,star_star,AddSubgroup.coe_neg]
    rw [← neg_sub,smul_neg,smul_neg]
  simp [complexify,hr,hi]

variable {κ : Type*} {W : κ → Type*}
  [∀ i,AddCommGroup (W i)] [∀ i,Module ℂ (W i)]
  [∀ i,StarAddMonoid (W i)] [∀ i,StarModule ℂ (W i)]

lemma complexifyTuple_injective : Function.Injective (complexifyTuple (W:=W)) := by
  intro S T h
  funext i
  exact complexify_injective (congrFun h i)

/-- Real simultaneous control descends to genuine endomorphisms of the fixed
real spaces. This is an injective Lie-algebra descent, not a dimension assertion. -/
lemma tuple_lieSpan_of_complexification {α : Type*}
    (G : α → ∀ i,Module.End ℝ (selfAdjoint (W i)))
    (X : ∀ i,Module.End ℝ (selfAdjoint (W i)))
    (h : complexifyTuple X ∈ LieSubalgebra.lieSpan ℝ _
        (Set.range (fun a => complexifyTuple (G a)))) :
    X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range G) := by
  have he : Set.range (fun a => complexifyTuple (G a)) = complexifyTuple '' Set.range G := by
    exact Set.range_comp complexifyTuple G
  rw [he,← LieSubalgebra.map_lieSpan] at h
  rcases h with ⟨Y,hY,hYX⟩
  exact complexifyTuple_injective hYX ▸ hY

end HarmonicCounterexample.RealForm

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
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.ComplexAngular
open Module
open HarmonicCounterexample.RealForm

lemma complexify_harmonicEnd_conj {l : ℕ} (T : Module.End ℝ (realHarmonicSpace l)) :
    (spaceRealConjugation l).conj (complexify T)=complexify T := by
  apply LinearMap.ext
  intro x
  change star (complexify T (star x))=complexify T x
  rw [complexify_star,star_star]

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
open scoped BigOperators
open Matrix
open scoped BigOperators ComplexStarModule
open Module

namespace HarmonicCounterexample.Control
open Module HarmonicCounterexample.RealForm HarmonicCounterexample.ComplexAngular
open HarmonicCounterexample.Berger
attribute [local instance 100] LieRing.ofAssociativeRing

lemma complexify_realHarmonicTupleGenerator (L : ℕ) (c : Fin L → ℝ)
    (J : ComplexStructure (Fin 8 ⊕ Fin 8)) :
    complexifyTuple (realHarmonicTupleGenerator L c J)=
      harmonicTupleGenerator L (fun l => (c l:ℂ)) J := by
  funext l
  exact complexify_restrictReal _ (harmonicEnd_star_of_conj _
    (harmonic_weighted_generator_real (l.val+2) (c l) J))

/-- Source simultaneous controllability, now on GENUINE real harmonic spaces
with their actual real dimensions and actual real endomorphism traces. -/
theorem harmonic_simultaneous_actual_real_oai (L : ℕ) (c : Fin L → ℝ)
    (hc : ∀ l,c l ≠ 0)
    {X : ∀ l : Fin L,Module.End ℝ (realHarmonicSpace (l.val+2))}
    (hX : ∀ l,LinearMap.trace ℝ _ (X l)=0) :
    X ∈ LieSubalgebra.lieSpan ℝ _ (Set.range (realHarmonicTupleGenerator L c)) := by
  apply tuple_lieSpan_of_complexification
  have htr (l : Fin L) : LinearMap.trace ℂ _ (complexify (X l))=0 := by
    let : FiniteDimensional ℝ (realHarmonicSpace (l.val+2)) :=
      FiniteDimensional.of_surjective realPart realPart_surjective
    rw [complexify_trace (Module.finBasis ℝ _),hX l,Complex.ofReal_zero]
  have h := harmonic_simultaneous_real_end L c hc htr
    (fun l => complexify_harmonicEnd_conj (X l))
  simp only [complexify_realHarmonicTupleGenerator]
  exact h

end HarmonicCounterexample.Control

end

end OAI
end

theorem solution : type_of% @OAI.HarmonicCounterexample.Control.harmonic_simultaneous_actual_real_oai := @OAI.HarmonicCounterexample.Control.harmonic_simultaneous_actual_real_oai
