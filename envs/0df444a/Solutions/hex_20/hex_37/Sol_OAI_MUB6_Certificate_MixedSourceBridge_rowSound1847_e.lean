-- Prove2me | solution 1 for OAI.MUB6.Certificate.MixedSourceBridge.rowSound1847_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-08T22:08:27.341661+00:00
-- url     : https://prove2.me/submissions/5d1752dc-babf-4a7c-8b8a-5b23c57c6f3d

import Mathlib
import Lean.Elab.Tactic.Omega
import Definitions.hex_17.hex_08.Def_MUBSix
import Definitions.hex_c9.hex_5e.Def_OAIQ106E070
import Definitions.hex_4f.hex_5e.Def_OAIQ106E086
import Definitions.hex_32.hex_6e.Def_OAIQ106E091
import Definitions.hex_0f.hex_1c.Def_OAIQ106E092
import Definitions.hex_0a.hex_49.Def_OAIQ106E105
import Definitions.hex_db.hex_5f.Def_OAIQ106E107
import Definitions.hex_3f.hex_60.Def_OAIQ106E110
import Definitions.hex_94.hex_50.Def_OAIQ106E113
import Definitions.hex_3d.hex_f6.Def_OAIQ106E114
import Definitions.hex_e8.hex_76.Def_OAIQ106E119
import Definitions.hex_ab.hex_d3.Def_OAIQ106E120
import Definitions.hex_a8.hex_a4.Def_OAIQ106E125
import Definitions.hex_98.hex_6d.Def_OAIQ106E140
import Definitions.hex_56.hex_21.Def_OAIQ106E141
import Definitions.hex_95.hex_b8.Def_OAIQ106E142
import Definitions.hex_b5.hex_f2.Def_OAIQ106E143
import Definitions.hex_9c.hex_b1.Def_OAIQ106E144
import Definitions.hex_2f.hex_58.Def_OAIQ106E145
import Definitions.hex_20.hex_87.Def_OAIQ106E146
import Definitions.hex_63.hex_50.Def_OAIQ106E147
import Definitions.hex_a1.hex_ba.Def_OAIQ106E148
import Definitions.hex_e2.hex_5a.Def_OAIQ106E170
import Definitions.hex_df.hex_1b.Def_OAIQ106E171
import Theorems.hex_e8.hex_01.Thm_OAI_MUB6_Certificate_MixedSemantics_sound3206_e

section
-- module Solutions.OAIQ106_MUB.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_Definitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mathematical definitions for the exact Fourier companion.

The character normalization is exactly 1/6, not an unnormalized sum.
-/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem unit_ne_zero {z : ℂ} (hz : Complex.normSq z = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

theorem character_add (x : Coord → ℂ) (hx : ∀ i, x i ≠ 0) (a b : Charge) :
    character x (a + b) = character x a * character x b := by
  simp only [character, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Completion_Superoperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Realignment of a self-adjoint projection

The complement operator in Weiner's argument is an orthogonal projection whose
matrix is invariant under realignment. Its columns therefore form a finite
Kraus family; choosing an orthonormal basis of its range is unnecessary.
-/

namespace MUB6.Weiner

open Matrix
open scoped BigOperators ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma applySuper_one_entry (C : Matrix (n × n) (n × n) ℂ) (i j : n) :
    applySuper C 1 i j = ∑ k, C (i, j) (k, k) := by
  simp [applySuper, Fintype.sum_prod_type, Matrix.one_apply]

/-- A Hermitian idempotent with zero trace is zero. -/
theorem hermitian_idempotent_eq_zero_of_trace_zero {I : Type*} [Fintype I]
    (C : Matrix I I ℂ) (hherm : Cᴴ = C) (hidem : C * C = C)
    (htrace : C.trace = 0) : C = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rwa [hherm, hidem]

end MUB6.Weiner

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Completion_Complement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The concrete complement supermatrix

The Hermitian and realignment symmetries are algebraic identities for arbitrary
complex vectors. Orthonormality and mutual unbiasedness are needed for the
separate unitality and idempotence identities.
-/

namespace MUB6.Weiner

open Matrix
open scoped BigOperators

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

omit [Fintype n] in
lemma traceMatrix_hermitian : (traceMatrix : Matrix (n × n) (n × n) ℂ)ᴴ = traceMatrix := by
  ext p q
  simp [traceMatrix, Matrix.conjTranspose_apply, and_comm]

omit [Fintype n] [DecidableEq n] in
lemma pinchingMatrix_hermitian (v : κ → n → ℂ) : (pinchingMatrix v)ᴴ = pinchingMatrix v := by
  ext p q
  simp only [Matrix.conjTranspose_apply, pinchingMatrix, star_sum, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [Fintype n] in
lemma complementMatrix_hermitian (v : ι → κ → n → ℂ) :
    (complementMatrix v)ᴴ = complementMatrix v := by
  simp [complementMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sum, traceMatrix_hermitian, pinchingMatrix_hermitian]

lemma traceMatrix_trace : (traceMatrix : Matrix (n × n) (n × n) ℂ).trace = Fintype.card n := by
  simp only [Matrix.trace, Matrix.diag, traceMatrix, and_self]
  rw [Fintype.sum_prod_type]
  simp

lemma traceMatrix_square : (traceMatrix : Matrix (n × n) (n × n) ℂ) * traceMatrix =
    (Fintype.card n : ℂ) • traceMatrix := by
  ext p q
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [Matrix.mul_apply, traceMatrix, Fintype.sum_prod_type, hp, hq]

/-- Composing a unital map with the trace map leaves the trace map unchanged. -/
lemma mul_traceMatrix_of_unital (C : Matrix (n × n) (n × n) ℂ)
    (hC : applySuper C 1 = 1) : C * traceMatrix = traceMatrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases hkl : k = l
  · subst l
    have h := congrArg (fun X : Matrix n n ℂ => X i j) hC
    rw [applySuper_one_entry] at h
    simpa [Matrix.mul_apply, traceMatrix, Fintype.sum_prod_type, Matrix.one_apply] using h
  · simp [Matrix.mul_apply, traceMatrix, hkl]

/-- Self-adjoint unital maps also leave the trace map unchanged on the other side. -/
lemma traceMatrix_mul_of_hermitian_unital (C : Matrix (n × n) (n × n) ℂ)
    (hherm : Cᴴ = C) (hC : applySuper C 1 = 1) : traceMatrix * C = traceMatrix := by
  have h := congrArg Matrix.conjTranspose (mul_traceMatrix_of_unital C hC)
  simpa only [Matrix.conjTranspose_mul, traceMatrix_hermitian, hherm] using h

/-- A pinching supermatrix is unital when its vectors are unit and complete. -/
lemma pinchingMatrix_unital (v : κ → n → ℂ)
    (hnorm : ∀ a, ∑ i, star (v a i) * v a i = 1)
    (hcomplete : ∀ i j, ∑ a, v a i * star (v a j) = if i = j then 1 else 0) :
    applySuper (pinchingMatrix v) 1 = 1 := by
  ext i j
  rw [applySuper_one_entry]
  change (∑ k, ∑ a, v a i * star (v a j) * star (v a k) * v a k) = _
  rw [Finset.sum_comm]
  have hinner (a : κ) :
      (∑ k, v a i * star (v a j) * star (v a k) * v a k) = v a i * star (v a j) := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hnorm]
    simp
  simp only [hinner]
  simpa [Matrix.one_apply] using hcomplete i j

omit [DecidableEq n] in
/-- Unit input vectors give the exact trace of a pinching supermatrix. -/
lemma pinchingMatrix_trace (v : κ → n → ℂ)
    (hnorm : ∀ a, ∑ i, star (v a i) * v a i = 1) :
    (pinchingMatrix v).trace = Fintype.card κ := by
  have hexpand : (pinchingMatrix v).trace =
      ∑ a, (∑ i, star (v a i) * v a i) * (∑ j, star (v a j) * v a j) := by
    simp only [Matrix.trace, Matrix.diag, pinchingMatrix]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand]
  simp only [hnorm, one_mul]
  simp

end MUB6.Weiner

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Completion_Frame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Rank-one frame identities used to calculate the complement projection. -/

namespace MUB6.Weiner

open Matrix
open scoped BigOperators

variable {I κ η n : Type*} [Fintype I] [Fintype κ] [Fintype η] [Fintype n]

lemma frameOperator_idempotent [DecidableEq κ] (v : κ → I → ℂ)
    (hv : ∀ a b, star (v a) ⬝ᵥ v b = if a = b then 1 else 0) :
    frameOperator v * frameOperator v = frameOperator v := by
  classical
  simp only [frameOperator, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.vecMulVec_mul_vecMulVec, hv]
  simp [apply_ite]

lemma frameOperator_mul (v : κ → I → ℂ) (w : η → I → ℂ) (c : ℂ)
    (hvw : ∀ a b, star (v a) ⬝ᵥ w b = c) :
    frameOperator v * frameOperator w = c • Matrix.vecMulVec (∑ a, v a) (star (∑ b, w b)) := by
  classical
  simp only [frameOperator, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.vecMulVec_mul_vecMulVec, hvw, Matrix.vecMulVec_smul]
  ext i j
  simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]

lemma projectorVector_inner (v w : n → ℂ) :
    star (projectorVector v) ⬝ᵥ projectorVector w =
      (star v ⬝ᵥ w) * star (star v ⬝ᵥ w) := by
  simp only [dotProduct, projectorVector, Pi.star_apply, star_sum, star_mul, star_star,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype n] in
lemma pinchingMatrix_eq_frameOperator [DecidableEq n] (v : κ → n → ℂ) :
    pinchingMatrix v = frameOperator (fun a => projectorVector (v a)) := by
  ext p q
  simp only [pinchingMatrix, frameOperator, Matrix.sum_apply, Matrix.vecMulVec_apply,
    projectorVector, Pi.star_apply, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro a _
  ring

end MUB6.Weiner

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Completion_ComplementAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Algebra of the missing-basis projection

The six diagonal expectation operators and the trace operator satisfy a small
multiplication table. The proof shows that the resulting complement operator
is idempotent, using ring algebra rather than numerical approximation.
-/

namespace MUB6.Weiner

variable {R : Type*} [Ring R]

open scoped BigOperators

/-- A finite family of idempotents whose off-diagonal products are one common
operator has an explicit square for its sum. -/
theorem sum_pairwise_projection_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → R) (P : R)
    (h : ∀ i j, D i * D j = if i = j then D i else P) :
    (∑ i, D i) * (∑ i, D i) = (∑ i, D i) +
      ((Fintype.card ι : R) ^ 2 - (Fintype.card ι : R)) * P := by
  have h' (i j : ι) : D i * D j = (if i = j then D i - P else 0) + P := by
    rw [h]
    split_ifs <;> simp
  simp_rw [Finset.sum_mul, Finset.mul_sum, h', Finset.sum_add_distrib]
  simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  noncomm_ring

/-- The analogous complement for seven expectations in dimension six is also
idempotent. Together with its zero trace this yields the complete-family moment
identity. -/
theorem complete_complement_idempotent (S W : R)
    (hSS : S * S = S + 7 * W)
    (hSW : S * W = 7 * W) (hWS : W * S = 7 * W)
    (hWW : W * W = 6 * W) :
    (1 + W - S) * (1 + W - S) = 1 + W - S := by
  noncomm_ring [hSS, hSW, hWS, hWW]

end MUB6.Weiner

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Completion_OrthogonalPinching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact multiplication tables for six and seven unbiased pinching operators. -/

namespace MUB6.Weiner

open Matrix
open scoped BigOperators

lemma seven_projection_sum_square (D : Fin 7 → SuperSix)
    (hpair : ∀ r s, D r * D s = if r = s then D r else (1 / 6 : ℂ) • traceMatrix) :
    (∑ r, D r) * (∑ r, D r) = (∑ r, D r) + 7 * traceMatrix := by
  have h := sum_pairwise_projection_square D ((1 / 6 : ℂ) • traceMatrix) hpair
  norm_num at h
  have hcoeff : (1 / 6 : ℂ) • ((42 : SuperSix) * traceMatrix) = 7 * traceMatrix := by
    ext p q
    norm_num [Matrix.mul_apply, Matrix.ofNat_apply, ite_mul]
    ring
  rwa [hcoeff] at h

lemma projection_sum_mul_traceMatrix {m : ℕ} (D : Fin m → SuperSix)
    (hunital : ∀ r, applySuper (D r) 1 = 1) :
    (∑ r, D r) * traceMatrix = (m : SuperSix) * traceMatrix := by
  simp only [Matrix.sum_mul, mul_traceMatrix_of_unital _ (hunital _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma traceMatrix_mul_projection_sum {m : ℕ} (D : Fin m → SuperSix)
    (hherm : ∀ r, (D r)ᴴ = D r) (hunital : ∀ r, applySuper (D r) 1 = 1) :
    traceMatrix * (∑ r, D r) = (m : SuperSix) * traceMatrix := by
  simp only [Matrix.mul_sum, traceMatrix_mul_of_hermitian_unital _ (hherm _) (hunital _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma traceMatrix_six_square : (traceMatrix : SuperSix) * traceMatrix = 6 * traceMatrix := by
  calc
    (traceMatrix : SuperSix) * traceMatrix = (6 : ℂ) • traceMatrix := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using (traceMatrix_square (n := Fin 6))
    _ = 6 * traceMatrix := by
      ext p q
      norm_num [Matrix.mul_apply, Matrix.ofNat_apply, ite_mul]

/-- The complete seven-basis complement is idempotent as well. -/
theorem seven_complement_idempotent (D : Fin 7 → SuperSix)
    (hpair : ∀ r s, D r * D s = if r = s then D r else (1 / 6 : ℂ) • traceMatrix)
    (hherm : ∀ r, (D r)ᴴ = D r) (hunital : ∀ r, applySuper (D r) 1 = 1) :
    (1 + traceMatrix - ∑ r, D r) * (1 + traceMatrix - ∑ r, D r) =
      1 + traceMatrix - ∑ r, D r :=
  complete_complement_idempotent _ _ (seven_projection_sum_square D hpair)
    (projection_sum_mul_traceMatrix D hunital)
    (traceMatrix_mul_projection_sum D hherm hunital) traceMatrix_six_square

end MUB6.Weiner

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Completion_BasisFrame
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The rank-one frames associated with actual orthonormal and unbiased bases. -/

namespace MUB6.Weiner

open Matrix
open scoped BigOperators

lemma basisCoordinates_unit (b : MUB6.Basis) (a : Coord) :
    ∑ i, star (basisCoordinates b a i) * basisCoordinates b a i = 1 := by
  simpa only [basisCoordinates, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
    using b.inner_eq_one a

lemma basisCoordinates_complete (b : MUB6.Basis) (i j : Coord) :
    ∑ a, basisCoordinates b a i * star (basisCoordinates b a j) =
      if i = j then 1 else 0 := by
  have h := (EuclideanSpace.basisFun Coord ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hij := congrArg (fun A : CMatrix => A i j) h
  simpa [basisCoordinates, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Module.Basis.toMatrix_apply, Matrix.one_apply] using hij

lemma basis_projectorVector_sum (b : MUB6.Basis) :
    (∑ a, projectorVector (basisCoordinates b a)) = traceVector := by
  funext p
  simpa only [Finset.sum_apply, projectorVector, traceVector] using
    basisCoordinates_complete b p.1 p.2

lemma traceVector_outer : Matrix.vecMulVec traceVector (star traceVector) =
    (traceMatrix : Matrix (Coord × Coord) (Coord × Coord) ℂ) := by
  ext p q
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [Matrix.vecMulVec_apply, traceVector, traceMatrix, hp, hq]

lemma basis_projector_inner (b c : MUB6.Basis) (a d : Coord) :
    star (projectorVector (basisCoordinates b a)) ⬝ᵥ
      projectorVector (basisCoordinates c d) =
        inner ℂ (b a) (c d) * star (inner ℂ (b a) (c d)) := by
  rw [projectorVector_inner]
  have h : star (basisCoordinates b a) ⬝ᵥ basisCoordinates c d = inner ℂ (b a) (c d) := by
    change star (b a).ofLp ⬝ᵥ (c d).ofLp = inner ℂ (b a) (c d)
    rw [dotProduct_comm]
    exact (EuclideanSpace.inner_eq_star_dotProduct (b a) (c d)).symm
  rw [h]

lemma basis_pinching_idempotent (b : MUB6.Basis) :
    pinchingMatrix (basisCoordinates b) * pinchingMatrix (basisCoordinates b) =
      pinchingMatrix (basisCoordinates b) := by
  simp only [pinchingMatrix_eq_frameOperator]
  apply frameOperator_idempotent
  intro a c
  rw [basis_projector_inner]
  rw [b.inner_eq_ite]
  split_ifs <;> simp

lemma mub_pinching_mul {m : ℕ} (B : Fin m → MUB6.Basis) (hB : IsMUBFamily B)
    (r s : Fin m) (hrs : r ≠ s) :
    pinchingMatrix (basisCoordinates (B r)) * pinchingMatrix (basisCoordinates (B s)) =
      (1 / 6 : ℂ) • (traceMatrix : Matrix (Coord × Coord) (Coord × Coord) ℂ) := by
  rw [pinchingMatrix_eq_frameOperator, pinchingMatrix_eq_frameOperator]
  have hov : ∀ a b, star (projectorVector (basisCoordinates (B r) a)) ⬝ᵥ
      projectorVector (basisCoordinates (B s) b) = (1 / 6 : ℂ) := by
    intro a b
    rw [basis_projector_inner]
    rw [Complex.star_def, Complex.mul_conj, hB r s hrs a b]
    norm_num
  have h := frameOperator_mul
    (fun a => projectorVector (basisCoordinates (B r) a))
    (fun b => projectorVector (basisCoordinates (B s) b)) (1 / 6 : ℂ) hov
  rwa [basis_projectorVector_sum, basis_projectorVector_sum, traceVector_outer] at h

lemma basis_pinching_unital (b : MUB6.Basis) :
    applySuper (pinchingMatrix (basisCoordinates b)) 1 = 1 :=
  pinchingMatrix_unital (basisCoordinates b) (basisCoordinates_unit b) (basisCoordinates_complete b)

lemma basis_pinching_trace (b : MUB6.Basis) :
    (pinchingMatrix (basisCoordinates b)).trace = 6 := by
  simpa using pinchingMatrix_trace (basisCoordinates b) (basisCoordinates_unit b)

lemma basis_pinching_pair {m : ℕ} (B : Fin m → MUB6.Basis) (hB : IsMUBFamily B)
    (r s : Fin m) :
    pinchingMatrix (basisCoordinates (B r)) * pinchingMatrix (basisCoordinates (B s)) =
      if r = s then pinchingMatrix (basisCoordinates (B r))
      else (1 / 6 : ℂ) • traceMatrix := by
  split_ifs with h
  · subst s
    exact basis_pinching_idempotent (B r)
  · exact mub_pinching_mul B hB r s h

/-- The Hilbert--Schmidt complement vanishes for seven unbiased bases. -/
theorem complete_basis_complement_eq_zero (B : Fin 7 → MUB6.Basis) (hB : IsMUBFamily B) :
    complementMatrix (fun r => basisCoordinates (B r)) = 0 := by
  apply hermitian_idempotent_eq_zero_of_trace_zero
  · exact complementMatrix_hermitian _
  · exact seven_complement_idempotent _ (basis_pinching_pair B hB)
      (fun r => pinchingMatrix_hermitian (basisCoordinates (B r)))
      (fun r => basis_pinching_unital (B r))
  · norm_num [complementMatrix, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sum,
      traceMatrix_trace, basis_pinching_trace]

/-- Entrywise fourth moment of a complete family of seven orthonormal bases. -/
theorem complete_basis_fourth_moment (B : Fin 7 → MUB6.Basis) (hB : IsMUBFamily B)
    (i j k l : Coord) :
    (∑ r, ∑ a, B r a i * star (B r a j) * star (B r a k) * B r a l) =
      (if i = k ∧ j = l then 1 else 0) + (if i = j ∧ k = l then 1 else 0) := by
  have h := congrArg (fun C : SuperSix => C (i, j) (k, l))
    (complete_basis_complement_eq_zero B hB)
  simp only [complementMatrix, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.zero_apply] at h
  simpa only [pinchingMatrix, basisCoordinates, Matrix.one_apply, Prod.mk.injEq,
    traceMatrix] using (sub_eq_zero.mp h).symm

/-- A common unitary change of coordinates preserves mutual unbiasedness. -/
lemma isMUBFamily_map {m : ℕ} (B : Fin m → MUB6.Basis) (hB : IsMUBFamily B)
    (U : Space ≃ₗᵢ[ℂ] Space) : IsMUBFamily (fun r => (B r).map U) := by
  intro r s hrs i j
  simpa only [OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map] using hB r s hrs i j

/-- The complete-family fourth moment in coordinates of any reference basis. -/
theorem complete_basis_fourth_moment_relative (B : Fin 7 → MUB6.Basis) (hB : IsMUBFamily B)
    (ref : MUB6.Basis) (i j k l : Coord) :
    (∑ r, ∑ a, inner ℂ (ref i) (B r a) * star (inner ℂ (ref j) (B r a)) *
      star (inner ℂ (ref k) (B r a)) * inner ℂ (ref l) (B r a)) =
      (if i = k ∧ j = l then 1 else 0) + (if i = j ∧ k = l then 1 else 0) := by
  have h := complete_basis_fourth_moment (fun r => (B r).map ref.repr)
    (isMUBFamily_map B hB ref.repr) i j k l
  simpa only [OrthonormalBasis.map_apply, OrthonormalBasis.repr_apply_apply] using h

end MUB6.Weiner

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Fourier_Characters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem unit_inv_eq_conj {z : ℂ} (hz : Complex.normSq z = 1) : z⁻¹ = conj z := by
  simp [Complex.inv_def, hz]

theorem character_neg (x : Coord → ℂ) (hx : ∀ i, Complex.normSq (x i) = 1)
    (a : Charge) : character x (-a) = conj (character x a) := by
  simp only [character, Pi.neg_apply, zpow_neg, map_prod, map_zpow₀]
  apply Finset.prod_congr rfl
  intro i _
  rw [← unit_inv_eq_conj (hx i), inv_zpow]

theorem g_neg {H : CMatrix} (hH : IsHadamard H) (a : Charge) :
    g H (-a) = conj (g H a) := by
  simp only [g, character_neg _ (fun i => hH.1 i _) a, map_mul, map_sum,
    map_inv₀, map_ofNat]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_Hadamard
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate
open Matrix

namespace MUB6

theorem IsHadamard.row_gram {H : CMatrix} (hH : IsHadamard H) :
    H * Hᴴ = (6 : ℂ) • (1 : CMatrix) := by
  have hl : ((6 : ℂ)⁻¹ • Hᴴ) * H = (1 : CMatrix) := by
    rw [smul_mul_assoc, hH.2, smul_smul]
    norm_num
  have hr := mul_eq_one_comm.mp hl
  rw [mul_smul_comm] at hr
  have hs := congrArg (fun M : CMatrix => (6 : ℂ) • M) hr
  simpa only [smul_smul, mul_inv_cancel₀ (by norm_num : (6 : ℂ) ≠ 0), one_smul]
    using hs

theorem IsHadamard.column_orthogonal {H : CMatrix} (hH : IsHadamard H)
    (i j : Coord) :
    ∑ k, conj (H k i) * H k j = if i = j then 6 else 0 := by
  have h := congrArg (fun M : CMatrix => M i j) hH.2
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem IsHadamard.row_orthogonal {H : CMatrix} (hH : IsHadamard H)
    (i j : Coord) :
    ∑ k, H i k * conj (H j k) = if i = j then 6 else 0 := by
  have h := congrArg (fun M : CMatrix => M i j) hH.row_gram
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem IsHadamard.transpose {H : CMatrix} (hH : IsHadamard H) :
    IsHadamard H.transpose := by
  refine ⟨fun i j => hH.1 j i, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using
    hH.row_orthogonal j i

theorem character_single (x : Coord → ℂ) (i : Coord) (n : ℤ) :
    character x (Pi.single i n) = x i ^ n := by
  classical
  simp [character, Pi.single_apply]

theorem character_difference (x : Coord → ℂ) (hx : ∀ k, Complex.normSq (x k) = 1)
    (i j : Coord) : character x (difference i j) = x i * conj (x j) := by
  rw [difference, sub_eq_add_neg, character_add x (fun k => unit_ne_zero (hx k)),
    character_neg x hx, character_single, character_single]
  simp

theorem g_difference {H : CMatrix} (hH : IsHadamard H) (i j : Coord) :
    g H (difference i j) = if i = j then 1 else 0 := by
  simp only [g, character_difference _ (fun k => hH.1 k _)]
  rw [hH.row_orthogonal]
  split_ifs <;> norm_num

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Bases_Transitions
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem sqrt_six_square : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
  have h : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

theorem sqrt_six_normSq : Complex.normSq (Real.sqrt 6 : ℂ) = 6 := by
  rw [Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

theorem transition_column_inner (b c d : Basis) (k l : Coord) :
    (∑ i, conj (transition b c i k) * transition b d i l) =
      6 * inner ℂ (c k) (d l) := by
  have hterm (i : Coord) : conj (transition b c i k) * transition b d i l =
      6 * (inner ℂ (c k) (b i) * inner ℂ (b i) (d l)) := by
    simp only [transition, map_mul, Complex.conj_ofReal, inner_conj_symm]
    calc
      _ = (Real.sqrt 6 : ℂ) ^ 2 *
        (inner ℂ (c k) (b i) * inner ℂ (b i) (d l)) := by ring
      _ = _ := by rw [sqrt_six_square]
  simp_rw [hterm]
  rw [← Finset.mul_sum, b.sum_inner_mul_inner]

theorem transition_isHadamard {m : ℕ} (B : Fin m → Basis) (hB : IsMUBFamily B)
    (r s : Fin m) (hrs : r ≠ s) : IsHadamard (transition (B r) (B s)) := by
  refine ⟨?_, ?_⟩
  · intro i k
    rw [transition, map_mul, sqrt_six_normSq, hB r s hrs i k]
    norm_num
  · ext i j
    change (∑ k, conj (transition (B r) (B s) k i) * transition (B r) (B s) k j) =
      (6 : ℂ) * (if i = j then 1 else 0)
    rw [transition_column_inner, (B s).inner_eq_ite]

theorem transition_reverse (b c : Basis) :
    transition c b = (transition b c).conjTranspose := by
  ext i j
  simp [transition, Matrix.conjTranspose_apply]

theorem transition_cross_normSq {m : ℕ} (B : Fin m → Basis) (hB : IsMUBFamily B)
    (ref : Basis) (s t : Fin m) (hst : s ≠ t) (k l : Coord) :
    Complex.normSq (∑ i, conj (transition ref (B s) i k) * transition ref (B t) i l) = 6 := by
  rw [transition_column_inner, map_mul, hB s t hst k l]
  norm_num [Complex.normSq_ofNat]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Fourier_ChargeDecomposition
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6

theorem weightMultiset_card (w : Coord → ℕ) :
    (weightMultiset w).card = ∑ i, w i := by
  have h (s : Finset Coord) : (∑ i ∈ s, Multiset.replicate (w i) i).card = ∑ i ∈ s, w i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert hi, Multiset.card_add, ih]
  exact h Finset.univ

theorem weightMultiset_count (w : Coord → ℕ) (k : Coord) :
    (weightMultiset w).count k = w k := by
  have h (s : Finset Coord) :
      (∑ i ∈ s, Multiset.replicate (w i) i).count k = ∑ i ∈ s, if i = k then w i else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert hi, Multiset.count_add, Multiset.count_replicate, ih]
  simpa [weightMultiset] using h Finset.univ

theorem positivePositions_card (a : Charge) : (positivePositions a).card = order a :=
  weightMultiset_card _

theorem negativePositions_card {a : Charge} (ha : Balanced a) :
    (negativePositions a).card = order a := by
  have h : (∑ i, ((a i).toNat : ℤ)) - ∑ i, ((-a i).toNat : ℤ) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [Int.toNat_sub_toNat_neg] using (show ∑ i, a i = 0 from ha)
  rw [negativePositions, weightMultiset_card, order]
  exact_mod_cast (sub_eq_zero.mp h).symm

theorem charge_eq_counts (a : Charge) (k : Coord) :
    a k = ((positivePositions a).count k : ℤ) - (negativePositions a).count k := by
  rw [positivePositions, negativePositions, weightMultiset_count, weightMultiset_count]
  exact (Int.toNat_sub_toNat_neg _).symm

theorem positive_negative_ne {a : Charge} {i j : Coord}
    (hi : i ∈ positivePositions a) (hj : j ∈ negativePositions a) : i ≠ j := by
  intro h
  subst j
  rw [← Multiset.count_pos, positivePositions, weightMultiset_count] at hi
  rw [← Multiset.count_pos, negativePositions, weightMultiset_count] at hj
  have hp := Int.pos_iff_toNat_pos.mpr hi
  have hn := Int.pos_iff_toNat_pos.mpr hj
  omega

/-- A balanced charge of order one is one positive and one negative coordinate. -/
theorem order_one_decomposition {a : Charge} (ha : Balanced a) (ho : order a = 1) :
    ∃ i j, i ≠ j ∧ a = difference i j := by
  obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp ((positivePositions_card a).trans ho)
  obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp ((negativePositions_card ha).trans ho)
  refine ⟨i, j, positive_negative_ne (a := a) (by simp [hi]) (by simp [hj]), ?_⟩
  funext k
  rw [charge_eq_counts a k, hi, hj]
  simp [difference, Pi.single_apply, Multiset.count_singleton, eq_comm]

/-- An order-two charge has two positive and two negative positions, allowing
repetitions on either side but no cancellation between the sides. -/
theorem order_two_decomposition {a : Charge} (ha : Balanced a) (ho : order a = 2) :
    ∃ i l j k, i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧
      a = difference i j + difference l k := by
  obtain ⟨i, l, hi⟩ := Multiset.card_eq_two.mp ((positivePositions_card a).trans ho)
  obtain ⟨j, k, hj⟩ := Multiset.card_eq_two.mp ((negativePositions_card ha).trans ho)
  have hip : i ∈ positivePositions a := by simp [hi]
  have hlp : l ∈ positivePositions a := by simp [hi]
  have hjn : j ∈ negativePositions a := by simp [hj]
  have hkn : k ∈ negativePositions a := by simp [hj]
  refine ⟨i, l, j, k, positive_negative_ne hip hjn, positive_negative_ne hip hkn,
    positive_negative_ne hlp hjn, positive_negative_ne hlp hkn, ?_⟩
  funext t
  rw [charge_eq_counts a t, hi, hj]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Pi.add_apply,
    difference, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> omega

theorem g_order_one {H : CMatrix} (hH : IsHadamard H) {a : Charge}
    (ha : Balanced a) (ho : order a = 1) : g H a = 0 := by
  obtain ⟨i, j, hij, rfl⟩ := order_one_decomposition ha ho
  simp [g_difference hH, hij]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_OffDiagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem offDiagSum_add_diag {V : Type*} [AddCommMonoid V] (f : Coord → Coord → V) :
    offDiagSum f + (∑ i, f i i) = ∑ i, ∑ j, f i j := by
  rw [offDiagSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_erase_add _ _ (Finset.mem_univ i)

theorem offDiagSum_sum {V ι : Type*} [AddCommMonoid V] [Fintype ι]
    (f : Coord → Coord → ι → V) :
    offDiagSum (fun i j => ∑ k, f i j k) =
      ∑ k, offDiagSum (fun i j => f i j k) := by
  unfold offDiagSum
  calc
    _ = ∑ i, ∑ k, ∑ j ∈ Finset.univ.erase i, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem offDiagSum_mul (c : ℂ) (f : Coord → Coord → ℂ) :
    offDiagSum (fun i j => c * f i j) = c * offDiagSum f := by
  simp only [offDiagSum, Finset.mul_sum]

theorem sum_mul_conj (z : Coord → ℂ) :
    (∑ i, ∑ j, z i * conj (z j)) = (Complex.normSq (∑ i, z i) : ℂ) := by
  rw [← Complex.mul_conj, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_DifferentMatrices
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem difference_reverse (i j : Coord) : difference j i = -difference i j := by
  simp [difference, neg_sub]

theorem cross_character_gram (x y : Coord → ℂ)
    (hx : ∀ i, Complex.normSq (x i) = 1) (hy : ∀ i, Complex.normSq (y i) = 1) :
    (∑ i, ∑ j, character x (difference i j) * character y (-difference i j)) =
      (Complex.normSq (∑ i, x i * conj (y i)) : ℂ) := by
  rw [← sum_mul_conj]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [character_neg y hy, character_difference x hx, character_difference y hy]
  simp only [map_mul, starRingEnd_apply, star_star]
  ring

theorem cross_character_offdiag (x y : Coord → ℂ)
    (hx : ∀ i, Complex.normSq (x i) = 1) (hy : ∀ i, Complex.normSq (y i) = 1)
    (hc : Complex.normSq (∑ i, x i * conj (y i)) = 6) :
    offDiagSum (fun i j => character x (difference i j) * character y (-difference i j)) = 0 := by
  have h := offDiagSum_add_diag
    (fun i j => character x (difference i j) * character y (-difference i j))
  rw [cross_character_gram x y hx hy, hc] at h
  have hd : (∑ i, character x (difference i i) * character y (-difference i i)) = (6 : ℂ) := by
    simp [difference]
  rw [hd] at h
  exact add_right_cancel (show _ + (6 : ℂ) = 0 + 6 by simpa using h)

theorem weighted_cross_character (x y : Coord → ℂ)
    (hx : ∀ i, Complex.normSq (x i) = 1) (hy : ∀ i, Complex.normSq (y i) = 1)
    (hc : Complex.normSq (∑ i, x i * conj (y i)) = 6) (a b : Charge) :
    offDiagSum (fun i j =>
      character x (a + difference i j) * character y (b + difference j i)) = 0 := by
  have he (i j : Coord) :
      character x (a + difference i j) * character y (b + difference j i) =
        (character x a * character y b) *
          (character x (difference i j) * character y (-difference i j)) := by
    rw [character_add x (fun i => unit_ne_zero (hx i)),
      character_add y (fun i => unit_ne_zero (hy i)), difference_reverse j i]
    ring_nf
  simp_rw [he]
  rw [offDiagSum_mul, cross_character_offdiag x y hx hy hc, mul_zero]

theorem g_product_expand (H K : CMatrix) (a b : Charge) :
    g H a * g K b = (6 : ℂ)⁻¹ * (6 : ℂ)⁻¹ *
      ∑ k, ∑ l, character (fun i => H i k) a * character (fun i => K i l) b := by
  unfold g
  calc
    _ = (6 : ℂ)⁻¹ * (6 : ℂ)⁻¹ *
      ((∑ k, character (fun i => H i k) a) * ∑ l, character (fun i => K i l) b) := by ring
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- The different-matrix Fourier identity from unbiasedness of every pair of
columns. The off-diagonal indexing lists each difference `e_i-e_j` once. -/
theorem different_matrices_identity {H K : CMatrix} (hH : IsHadamard H) (hK : IsHadamard K)
    (hc : ∀ k l, Complex.normSq (∑ i, H i k * conj (K i l)) = 6) (a b : Charge) :
    offDiagSum (fun i j => g H (a + difference i j) * g K (b + difference j i)) = 0 := by
  simp_rw [g_product_expand]
  rw [offDiagSum_mul, offDiagSum_sum]
  simp_rw [offDiagSum_sum]
  have hz : (∑ k, ∑ l, offDiagSum (fun i j =>
      character (fun r => H r k) (a + difference i j) *
        character (fun r => K r l) (b + difference j i))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    exact weighted_cross_character _ _ (fun i => hH.1 i k) (fun i => hK.1 i l) (hc k l) a b
  rw [hz, mul_zero]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Bases_CompleteFamily
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem relativeMatrix_isHadamard (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (s : Coord) : IsHadamard (relativeMatrix B r s) :=
  transition_isHadamard B hB r (r.succAbove s) (r.ne_succAbove s)

theorem relativeMatrix_cross (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (s t : Coord) (hst : s ≠ t) (k l : Coord) :
    Complex.normSq (∑ i, relativeMatrix B r s i k * conj (relativeMatrix B r t i l)) = 6 := by
  have ht : r.succAbove t ≠ r.succAbove s := by
    intro h
    exact hst (Fin.succAbove_right_injective h.symm)
  simpa only [relativeMatrix, mul_comm] using
    transition_cross_normSq B hB (B r) (r.succAbove t) (r.succAbove s) ht l k

theorem relativeMatrix_order_two_expansion (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (s i j k l : Coord) :
    g (relativeMatrix B r s) (difference i j + difference l k) =
      6 * ∑ a, fourthProduct (B r) (B (r.succAbove s)) i j k l a := by
  have hH := relativeMatrix_isHadamard B hB r s
  have ht (a : Coord) :
      (relativeMatrix B r s i a * conj (relativeMatrix B r s j a)) *
        (relativeMatrix B r s l a * conj (relativeMatrix B r s k a)) =
      36 * fourthProduct (B r) (B (r.succAbove s)) i j k l a := by
    simp only [relativeMatrix, transition, map_mul, Complex.conj_ofReal,
      fourthProduct, Complex.star_def]
    calc
      _ = ((Real.sqrt 6 : ℂ) ^ 2) ^ 2 *
          (inner ℂ (B r i) (B (r.succAbove s) a) *
            conj (inner ℂ (B r j) (B (r.succAbove s) a)) *
            conj (inner ℂ (B r k) (B (r.succAbove s) a)) *
            inner ℂ (B r l) (B (r.succAbove s) a)) := by ring
      _ = _ := by rw [sqrt_six_square]; ring
  simp only [g, character_add _ (fun i => unit_ne_zero (hH.1 i _)),
    character_difference _ (fun i => hH.1 i _)]
  simp_rw [ht]
  rw [← Finset.mul_sum]
  ring

theorem fourthProduct_self_zero (b : Basis) (i j k l : Coord) (hij : i ≠ j) :
    ∑ a, fourthProduct b b i j k l a = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have hz : inner ℂ (b i) (b a) * star (inner ℂ (b j) (b a)) = 0 := by
    rw [b.inner_eq_ite, b.inner_eq_ite]
    split_ifs <;> simp_all
  simp only [fourthProduct, hz, zero_mul]

/-- The order-two Fourier sum identity of a complete mutually unbiased family. -/
theorem complete_family_order_two (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) {a : Charge} (ha : Balanced a) (ho : order a = 2) :
    ∑ s, g (relativeMatrix B r s) a = 0 := by
  obtain ⟨i, l, j, k, hij, hik, _, _, rfl⟩ := order_two_decomposition ha ho
  have h := Weiner.complete_basis_fourth_moment_relative B hB (B r) i j k l
  change (∑ s, ∑ t, fourthProduct (B r) (B s) i j k l t) = _ at h
  rw [ite_eq_right (by simp [hik]), ite_eq_right (by simp [hij]), add_zero,
    Fin.sum_univ_succAbove _ r, fourthProduct_self_zero _ _ _ _ _ hij, zero_add] at h
  simp_rw [relativeMatrix_order_two_expansion B hB]
  rw [← Finset.mul_sum, h, mul_zero]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_Averages
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace MUB6

theorem average_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : κ → ℝ) : average (f ∘ e) = average f := by
  simp only [average, Fintype.card_congr e, Function.comp_apply, e.sum_comp]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_AverageAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem average_congr {f g : ι → ℝ} (h : ∀ i, f i = g i) :
    average f = average g := by
  congr 1
  exact funext h

theorem average_add (f g : ι → ℝ) :
    average (fun i => f i + g i) = average f + average g := by
  simp [average, Finset.sum_add_distrib, mul_add]

theorem average_mul (c : ℝ) (f : ι → ℝ) :
    average (fun i => c * f i) = c * average f := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem average_sum (f : ι → κ → ℝ) :
    average (fun i => ∑ k, f i k) = ∑ k, average (fun i => f i k) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_prod (f : ι × κ → ℝ) :
    average f = average (fun i => average (fun k => f (i, k))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv_rev,
    Fintype.sum_prod_type, ← Finset.mul_sum]
  ring

theorem average_comm (f : ι → κ → ℝ) :
    average (fun i => average (fun k => f i k)) =
      average (fun k => average (fun i => f i k)) := by
  simp only [average, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

theorem sum_eq_card_mul_average (f : ι → ℝ) :
    (∑ i, f i) = (Fintype.card ι : ℝ) * average f := by
  classical
  by_cases hc : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc
    simp [average]
  · have hcr : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hc
    simp only [average, ← mul_assoc, mul_inv_cancel₀ hcr, one_mul]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_Sampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite sampling identities. The splitting theorem below is the counting
step behind contraction of an order-one row; it is independent of the values
of the matrix entries and uses no certificate data. -/

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace MUB6.Sampling

variable {A B V : Type*} [Fintype A] [Fintype B] [AddCommMonoid V]

theorem sum_split_embedding (e : A ↪ B) (f : B → V) :
    (∑ b, f b) = (∑ a, f (e a)) + ∑ b : {b // b ∉ Set.range e}, f b := by
  classical
  let E : A ⊕ {b // b ∉ Set.range e} ≃ B :=
    (e.toEquivRange.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range e))
  have h := E.sum_comp f
  simpa [E, Fintype.sum_sum_type, Equiv.trans_apply, Equiv.sumCongr_apply] using h.symm

theorem sum_injective_extension {p : ℕ} (f : (Fin p ↪ B) → B → V) :
    (∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0)) =
      ∑ e : Fin p ↪ B, ∑ b : {b // b ∉ Set.range e}, f e b := by
  classical
  have h := (Equiv.embeddingFinSucc p B).sum_comp
    (fun x : Σ e : Fin p ↪ B, {b // b ∉ Set.range e} => f x.1 x.2)
  simpa [dropFirst, Fintype.sum_sigma] using h

theorem sum_samples_split {p : ℕ} (f : (Fin p ↪ B) → B → V) :
    (∑ e : Fin p ↪ B, ∑ b, f e b) =
      (∑ e : Fin p ↪ B, ∑ j, f e (e j)) +
      ∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0) := by
  classical
  calc
    _ = ∑ e : Fin p ↪ B,
        ((∑ j, f e (e j)) + ∑ b : {b // b ∉ Set.range e}, f e b) := by
      apply Finset.sum_congr rfl
      intro e _
      exact sum_split_embedding e (f e)
    _ = _ := by rw [Finset.sum_add_distrib, sum_injective_extension]

theorem sum_contraction {p : ℕ} (f : (Fin p ↪ B) → B → V)
    (h : ∀ e, ∑ b, f e b = 0) :
    (∑ j : Fin p, ∑ e : Fin p ↪ B, f e (e j)) +
      (∑ e : Fin (p + 1) ↪ B, f (dropFirst e) (e 0)) = 0 := by
  classical
  rw [Finset.sum_comm]
  rw [← sum_samples_split]
  simp [h]

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_SamplingAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MUB6.Sampling

theorem unused_card {p n : ℕ} (e : Fin p ↪ Fin n)
    [Fintype {i // i ∉ Set.range e}] :
    Fintype.card {i // i ∉ Set.range e} = n - p := by
  rw [Fintype.card_subtype_compl]
  have hr : Fintype.card {i // i ∈ Set.range e} = p := by
    rw [Fintype.card_range, Fintype.card_fin]
  rw [hr, Fintype.card_fin]

theorem embedding_succ_card (p n : ℕ) :
    Fintype.card (Fin (p + 1) ↪ Fin n) =
      Fintype.card (Fin p ↪ Fin n) * (n - p) := by
  rw [Fintype.card_congr (Equiv.embeddingFinSucc p (Fin n)), Fintype.card_sigma]
  simp only [unused_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem sum_dropFirst {p n : ℕ} (f : (Fin p ↪ Fin n) → ℝ) :
    (∑ e : Fin (p + 1) ↪ Fin n, f (dropFirst e)) =
      (n - p : ℕ) * ∑ e, f e := by
  have hs := sum_injective_extension (fun e (_ : Fin n) => f e)
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]

/-- Deleting a coordinate of a uniform injection leaves a uniform injection. -/
theorem average_dropFirst {p n : ℕ} (hp : p < n) (f : (Fin p ↪ Fin n) → ℝ) :
    average (fun e : Fin (p + 1) ↪ Fin n => f (dropFirst e)) = average f := by
  have hd : ((n - p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp)
  unfold average
  rw [embedding_succ_card, Nat.cast_mul, sum_dropFirst, mul_inv_rev]
  calc
    _ = (((n - p : ℕ) : ℝ)⁻¹ * (n - p : ℕ)) *
        ((Fintype.card (Fin p ↪ Fin n) : ℝ)⁻¹ * ∑ e, f e) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hd, one_mul]

/-- The normalized counting identity used for an order-one contraction.
At most n rows are sampled; the saturated boundary case is separate. -/
theorem average_contraction {p n : ℕ} (hp : p < n)
    (f : (Fin p ↪ Fin n) → Fin n → ℝ) (h : ∀ e, ∑ b, f e b = 0) :
    ((n - p : ℕ) : ℝ) *
      average (fun e : Fin (p + 1) ↪ Fin n => f (dropFirst e) (e 0)) +
      (∑ j : Fin p, average (fun e : Fin p ↪ Fin n => f e (e j))) = 0 := by
  have hd : ((n - p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hp)
  have hc : ((n - p : ℕ) : ℝ) * (Fintype.card (Fin (p + 1) ↪ Fin n) : ℝ)⁻¹ =
      (Fintype.card (Fin p ↪ Fin n) : ℝ)⁻¹ := by
    rw [embedding_succ_card, Nat.cast_mul, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hs := sum_contraction f h
  simp only [average]
  rw [← mul_assoc, hc, ← Finset.mul_sum, ← mul_add]
  rw [add_comm] at hs
  rw [hs, mul_zero]

end MUB6.Sampling

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_MomentSymmetry
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem injectiveMoment_iterated {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    injectiveMoment H A = average (fun ρ : Fin p ↪ Coord =>
      average (fun κ : Fin q ↪ Coord =>
        ((exponentMonomial H A ρ κ).re +
          (exponentMonomial H.transpose A ρ κ).re) / 2)) :=
  average_prod _

theorem injectiveMoment_reverse_iterated {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    (average (fun κ : Fin q ↪ Coord => average (fun ρ : Fin p ↪ Coord =>
      ((exponentMonomial H A ρ κ).re +
        (exponentMonomial H.transpose A ρ κ).re) / 2))) = injectiveMoment H A := by
  rw [average_comm]
  exact (injectiveMoment_iterated H A).symm

theorem exponentMonomial_transpose {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H A.transpose κ ρ = exponentMonomial H.transpose A ρ κ := by
  exact Finset.prod_comm

theorem injectiveMoment_transpose {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    injectiveMoment H A.transpose = injectiveMoment H A := by
  rw [injectiveMoment_iterated, injectiveMoment_iterated, average_comm]
  apply average_congr
  intro ρ
  apply average_congr
  intro κ
  rw [exponentMonomial_transpose, exponentMonomial_transpose]
  simp only [Matrix.transpose_transpose, add_comm]

theorem exponentMonomial_neg {p q : ℕ} (H : CMatrix)
    (hH : ∀ i j, Complex.normSq (H i j) = 1)
    (A : Matrix (Fin p) (Fin q) ℤ) (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H (-A) ρ κ = conj (exponentMonomial H A ρ κ) := by
  simp only [exponentMonomial, Matrix.neg_apply, zpow_neg, map_prod, map_zpow₀]
  apply Finset.prod_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro v _
  rw [← unit_inv_eq_conj (hH (ρ u) (κ v)), inv_zpow]

theorem injectiveMoment_neg {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin p) (Fin q) ℤ) : injectiveMoment H (-A) = injectiveMoment H A := by
  apply average_congr
  intro s
  rw [exponentMonomial_neg H hH.1, exponentMonomial_neg H.transpose hH.transpose.1]
  simp

theorem exponentMonomial_row_permutation {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin p))
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H (fun i j => A (σ i) j) ρ κ =
      exponentMonomial H A (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) κ := by
  unfold exponentMonomial
  simpa only [Equiv.embeddingCongr_apply, Function.Embedding.congr_apply,
    Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun i => ∏ j, H (ρ (σ.symm i)) (κ j) ^ A i j)

theorem injectiveMoment_row_permutation {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin p)) :
    injectiveMoment H (fun i j => A (σ i) j) = injectiveMoment H A := by
  rw [injectiveMoment_iterated H (fun i j => A (σ i) j), injectiveMoment_iterated H A]
  simp_rw [exponentMonomial_row_permutation H A σ,
    exponentMonomial_row_permutation H.transpose A σ]
  exact average_equiv (Equiv.embeddingCongr σ (Equiv.refl Coord))
    (fun ρ : Fin p ↪ Coord => average (fun κ : Fin q ↪ Coord =>
      ((exponentMonomial H A ρ κ).re +
        (exponentMonomial H.transpose A ρ κ).re) / 2))

theorem injectiveMoment_column_permutation {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) (σ : Equiv.Perm (Fin q)) :
    injectiveMoment H (fun i j => A i (σ j)) = injectiveMoment H A := by
  rw [← injectiveMoment_transpose H (fun i j => A i (σ j))]
  change injectiveMoment H (fun i j => A.transpose (σ i) j) = _
  rw [injectiveMoment_row_permutation, injectiveMoment_transpose]

theorem exponentMonomial_zero_first_row {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (hA : ∀ j, A 0 j = 0)
    (ρ : Fin (p + 1) ↪ Coord) (κ : Fin q ↪ Coord) :
    exponentMonomial H A ρ κ =
      exponentMonomial H (fun i j => A i.succ j) (Sampling.dropFirst ρ) κ := by
  simp only [exponentMonomial, Fin.prod_univ_succ, hA, zpow_zero,
    Finset.prod_const_one, one_mul]
  rfl

theorem injectiveMoment_zero_first_row {p q : ℕ} (hp : p < 6) (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (hA : ∀ j, A 0 j = 0) :
    injectiveMoment H A = injectiveMoment H (fun i j => A i.succ j) := by
  rw [injectiveMoment_iterated H A,
    injectiveMoment_iterated H (fun i j => A i.succ j)]
  simp_rw [exponentMonomial_zero_first_row H A hA,
    exponentMonomial_zero_first_row H.transpose A hA]
  exact Sampling.average_dropFirst hp
    (fun ρ : Fin p ↪ Coord => average (fun κ : Fin q ↪ Coord =>
      ((exponentMonomial H (fun i j => A i.succ j) ρ κ).re +
        (exponentMonomial H.transpose (fun i j => A i.succ j) ρ κ).re) / 2))

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_Canonical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Small semantic steps used by the generated canonicalization traces. Each
step preserves the actual averaged injective moment. The finite side conditions
(state dimensions, permutation inverses, and zero entries) are checked separately.
-/
noncomputable section
namespace MUB6.Certificate

/-- Move a zero row to the front and delete it. -/
theorem moment_delete_zero_row {p q : ℕ} (hp : p < 6) (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (σ : Equiv.Perm (Fin (p + 1)))
    (hzero : ∀ j, A (σ 0) j = 0) :
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i.succ) j) := by
  calc
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i) j) :=
      (injectiveMoment_row_permutation H A σ).symm
    _ = injectiveMoment H (fun i j => A (σ i.succ) j) :=
      injectiveMoment_zero_first_row hp H _ hzero

/-- The column version uses the transpose symmetry already present in the
manuscript's normalization. -/
theorem moment_delete_zero_column {p q : ℕ} (hq : q < 6) (H : CMatrix)
    (A : Matrix (Fin p) (Fin (q + 1)) ℤ) (σ : Equiv.Perm (Fin (q + 1)))
    (hzero : ∀ i, A i (σ 0) = 0) :
    injectiveMoment H A = injectiveMoment H (fun i j => A i (σ j.succ)) := by
  calc
    injectiveMoment H A = injectiveMoment H A.transpose :=
      (injectiveMoment_transpose H A).symm
    _ = injectiveMoment H (fun i j => A.transpose (σ i.succ) j) :=
      moment_delete_zero_row hq H A.transpose σ hzero
    _ = injectiveMoment H (fun i j => A i (σ j.succ)) :=
      injectiveMoment_transpose H (fun i j => A i (σ j.succ))

/-- Simultaneous row and column relabeling. -/
theorem moment_permute {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i) (τ j)) := by
  calc
    injectiveMoment H A = injectiveMoment H (fun i j => A (σ i) j) :=
      (injectiveMoment_row_permutation H A σ).symm
    _ = injectiveMoment H (fun i j => A (σ i) (τ j)) :=
      (injectiveMoment_column_permutation H (fun i j => A (σ i) j) τ).symm

end MUB6.Certificate

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Certificate_Interpretation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reindexing and averaging preserve the interpretation of sparse forms.
These algebraic facts connect finite checked coefficients to actual moments. -/
namespace MUB6.Certificate

namespace Sparse

variable {ι κ Ω : Type*}

theorem eval_average [Fintype Ω] (v : Sparse ι) (x : Ω → ι → ℝ) :
    eval v (fun i => average (fun ω => x ω i)) =
      average (fun ω => eval v (x ω)) := by
  induction v with
  | nil => simp
  | cons p v ih =>
    simp only [eval_cons, average_add, average_mul, ih]

end Sparse

end MUB6.Certificate

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Matrix_Equivalence
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem IsHadamard.permutations {H : CMatrix} (hH : IsHadamard H)
    (r c : Equiv.Perm Coord) : IsHadamard (fun i j => H (r i) (c j)) := by
  refine ⟨fun i j => hH.1 _ _, ?_⟩
  ext i j
  change (∑ k, conj (H (r k) (c i)) * H (r k) (c j)) =
    (6 : ℂ) * (if i = j then 1 else 0)
  rw [Equiv.sum_comp r (fun k => conj (H k (c i)) * H k (c j)), hH.column_orthogonal]
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> norm_num

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_PartitionExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

namespace MUB6

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    {z : ℂ} (hz : z ≠ 0) : (∏ i ∈ s, z ^ a i) = z ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hz]

theorem product_grouped {n k : ℕ} (label : Fin n → Fin k)
    (x : Fin k → ℂ) (hx : ∀ b, x b ≠ 0) (a : Fin n → ℤ) :
    (∏ j, x (label j) ^ a j) = ∏ b, x b ^ (∑ j with label j = b, a j) := by
  rw [← Finset.prod_fiberwise Finset.univ label]
  apply Finset.prod_congr rfl
  intro b _
  rw [← prod_zpow_eq_zpow_sum _ a (hx b)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem rawMonomial_grouped {p n k : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin k)
    (ρ : Fin p ↪ Coord) (κ : Fin k ↪ Coord) :
    rawMonomial H A ρ (fun j => κ (label j)) =
      exponentMonomial H (groupedColumns A label) ρ κ := by
  unfold rawMonomial exponentMonomial groupedColumns
  apply Finset.prod_congr rfl
  intro i _
  exact product_grouped label (fun b => H (ρ i) (κ b))
    (fun b => unit_ne_zero (hH.1 _ _)) (fun j => A i j)

theorem rowFourier_product_expand {p n : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin n) ℤ) (ρ : Fin p ↪ Coord) :
    (∏ j, rowFourier H ρ (fun i => A i j)) =
      (6 : ℂ)⁻¹ ^ n * ∑ κ : Fin n → Coord, rawMonomial H A ρ κ := by
  simp only [rowFourier, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro κ _
  exact Finset.prod_comm

/-- The unnormalized equality-partition identity. The factor `(6)_k` in
the manuscript is exactly the cardinality of the inner injection type. -/
theorem rowFourier_partition_expand {p n : ℕ} {P : Type*} [Fintype P]
    {H : CMatrix} (hH : IsHadamard H) (A : Matrix (Fin p) (Fin n) ℤ)
    (ρ : Fin p ↪ Coord) (F : EqualityPatterns.Family (Fin n) P)
    (cover : ∀ f : Fin n → Coord, ∃ s, ∀ i j,
      F.label s i = F.label s j ↔ f i = f j) :
    (∏ j, rowFourier H ρ (fun i => A i j)) =
      (6 : ℂ)⁻¹ ^ n * ∑ s, ∑ κ : Fin (F.blocks s) ↪ Coord,
        exponentMonomial H (groupedColumns A (F.label s)) ρ κ := by
  rw [rowFourier_product_expand]
  have hs := (F.assignmentsEquiv cover).sum_comp
    (fun κ : Fin n → Coord => rawMonomial H A ρ κ)
  change (∑ s : Σ s, Fin (F.blocks s) ↪ Coord,
    rawMonomial H A ρ (fun i => s.2 (F.label s.1 i))) = _ at hs
  rw [Fintype.sum_sigma] at hs
  rw [← hs]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro κ _
  exact rawMonomial_grouped hH A (F.label s) ρ κ

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_EmbeddedCharge
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem embedCharge_outside {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) (i : Coord)
    (hi : i ∉ Set.range ρ) : embedCharge ρ a i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem embedCharge_sum {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    ∑ i, embedCharge ρ a i = ∑ i, a i := by
  symm
  exact Fintype.sum_of_injective ρ ρ.injective a (embedCharge ρ a)
    (embedCharge_outside ρ a) (fun i => (embedCharge_apply ρ a i).symm)

theorem embedCharge_order {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    order (embedCharge ρ a) = ∑ i, (a i).toNat := by
  symm
  apply Fintype.sum_of_injective ρ ρ.injective (fun i => (a i).toNat)
    (fun i => (embedCharge ρ a i).toNat)
  · intro i hi
    rw [embedCharge_outside ρ a i hi]
    rfl
  · intro i
    rw [embedCharge_apply]

theorem embedCharge_neg {p : ℕ} (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    embedCharge ρ (-a) = -embedCharge ρ a := by
  funext i
  by_cases hi : i ∈ Set.range ρ
  · obtain ⟨j, rfl⟩ := hi
    simp
  · simp [Pi.neg_apply, embedCharge_outside ρ _ i hi]

theorem character_embedCharge {p : ℕ} (x : Coord → ℂ) (ρ : Fin p ↪ Coord)
    (a : Fin p → ℤ) : character x (embedCharge ρ a) = ∏ i, x (ρ i) ^ a i := by
  symm
  apply Fintype.prod_of_injective ρ ρ.injective (fun i => x (ρ i) ^ a i)
    (fun i => x i ^ embedCharge ρ a i)
  · intro i hi
    rw [embedCharge_outside ρ a i hi, zpow_zero]
  · intro i
    rw [embedCharge_apply]

theorem rowFourier_eq_g {p : ℕ} (H : CMatrix) (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier H ρ a = g H (embedCharge ρ a) := by
  simp only [rowFourier, g, character_embedCharge]

theorem rowFourier_neg {p : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier H ρ (-a) = conj (rowFourier H ρ a) := by
  rw [rowFourier_eq_g, embedCharge_neg, g_neg hH, rowFourier_eq_g]

theorem rowFourier_order_one {p : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) (ha : ∑ i, a i = 0)
    (ho : ∑ i, (a i).toNat = 1) : rowFourier H ρ a = 0 := by
  rw [rowFourier_eq_g]
  apply g_order_one hH
  · exact (embedCharge_sum ρ a).trans ha
  · exact (embedCharge_order ρ a).trans ho

theorem complete_family_row_order_two {p : ℕ} (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) (ha : ∑ i, a i = 0)
    (ho : ∑ i, (a i).toNat = 2) : ∑ s, rowFourier (relativeMatrix B r s) ρ a = 0 := by
  simp only [rowFourier_eq_g]
  exact complete_family_order_two B hB r ((embedCharge_sum ρ a).trans ha)
    ((embedCharge_order ρ a).trans ho)

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedMoments
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem mixedMoment_neg {p n l : ℕ} (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) :
    mixedMoment B (-A) label = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  apply average_congr
  intro τ
  have h : mixedIntegrand B (-A) label r ρ τ = conj (mixedIntegrand B A label r ρ τ) := by
    unfold mixedIntegrand
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact rowFourier_neg (relativeMatrix_isHadamard B hB r _) ρ _
  rw [h, Complex.conj_re]

theorem mixedMoment_factor_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin n)) :
    mixedMoment B (fun i j => A i (σ j)) (label ∘ σ) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  apply average_congr
  intro τ
  exact congrArg Complex.re (Equiv.prod_comp σ
    (fun j => rowFourier (relativeMatrix B r (τ (label j))) ρ (fun i => A i j)))

theorem rowFourier_row_permutation {p : ℕ} (H : CMatrix) (a : Fin p → ℤ)
    (σ : Equiv.Perm (Fin p)) (ρ : Fin p ↪ Coord) :
    rowFourier H ρ (a ∘ σ) =
      rowFourier H (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) a := by
  unfold rowFourier
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simpa only [Equiv.embeddingCongr_apply, Function.Embedding.congr_apply,
    Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.refl_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun i => H (ρ (σ.symm i)) k ^ a i)

theorem mixedMoment_row_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin p)) :
    mixedMoment B (fun i j => A (σ i) j) label = mixedMoment B A label := by
  apply average_congr
  intro r
  have h (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) :
      mixedIntegrand B (fun i j => A (σ i) j) label r ρ τ =
        mixedIntegrand B A label r (Equiv.embeddingCongr σ (Equiv.refl Coord) ρ) τ := by
    apply Finset.prod_congr rfl
    intro j _
    exact rowFourier_row_permutation _ (fun i => A i j) σ ρ
  simp_rw [h]
  exact average_equiv (Equiv.embeddingCongr σ (Equiv.refl Coord))
    (fun ρ : Fin p ↪ Coord => average (fun τ : Fin l ↪ Coord =>
      (mixedIntegrand B A label r ρ τ).re))

theorem mixedMoment_label_permutation {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (σ : Equiv.Perm (Fin l)) :
    mixedMoment B A (σ ∘ label) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  have h (τ : Fin l ↪ Coord) : mixedIntegrand B A (σ ∘ label) r ρ τ =
      mixedIntegrand B A label r ρ (Equiv.embeddingCongr σ.symm (Equiv.refl Coord) τ) := by
    rfl
  simp_rw [h]
  exact average_equiv (Equiv.embeddingCongr σ.symm (Equiv.refl Coord))
    (fun τ : Fin l ↪ Coord => (mixedIntegrand B A label r ρ τ).re)

theorem mixedMoment_order_one {p n l : ℕ} (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) (j : Fin n)
    (ha : ∑ i, A i j = 0) (ho : ∑ i, (A i j).toNat = 1) : mixedMoment B A label = 0 := by
  have h (r : Fin 7) (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) :
      mixedIntegrand B A label r ρ τ = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact rowFourier_order_one (relativeMatrix_isHadamard B hB r _) ρ _ ha ho
  simp [mixedMoment, h]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem rowFourier_zero_first {p : ℕ} (H : CMatrix) (a : Fin (p + 1) → ℤ)
    (ha : a 0 = 0) (ρ : Fin (p + 1) ↪ Coord) :
    rowFourier H ρ a = rowFourier H (Sampling.dropFirst ρ) (fun i => a i.succ) := by
  simp only [rowFourier, Fin.prod_univ_succ, ha, zpow_zero, one_mul]
  rfl

theorem mixedMoment_zero_first_row {p n l : ℕ} (hp : p < 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin (p + 1)) (Fin n) ℤ) (label : Fin n → Fin l)
    (hA : ∀ j, A 0 j = 0) :
    mixedMoment B A label = mixedMoment B (fun i j => A i.succ j) label := by
  apply average_congr
  intro r
  have h (ρ : Fin (p + 1) ↪ Coord) (τ : Fin l ↪ Coord) :
      mixedIntegrand B A label r ρ τ =
        mixedIntegrand B (fun i j => A i.succ j) label r (Sampling.dropFirst ρ) τ := by
    apply Finset.prod_congr rfl
    intro j _
    exact rowFourier_zero_first _ (fun i => A i j) (hA j) ρ
  simp_rw [h]
  exact Sampling.average_dropFirst hp
    (fun ρ : Fin p ↪ Coord => average (fun τ : Fin l ↪ Coord =>
      (mixedIntegrand B (fun i j => A i.succ j) label r ρ τ).re))

theorem mixedMoment_unused_first_label {p n l : ℕ} (hl : l < 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l) :
    mixedMoment B A (Fin.succ ∘ label) = mixedMoment B A label := by
  apply average_congr
  intro r
  apply average_congr
  intro ρ
  change average (fun τ : Fin (l + 1) ↪ Coord =>
    (mixedIntegrand B A label r ρ (Sampling.dropFirst τ)).re) = _
  exact Sampling.average_dropFirst hl
    (fun τ : Fin l ↪ Coord => (mixedIntegrand B A label r ρ τ).re)

/-- The source singleton-label contraction, before dividing by its positive
integer coefficient. The first factor has order two and its own label. -/
theorem mixedMoment_singleton_first {p n l : ℕ} (hl : l < 6)
    (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (A : Matrix (Fin p) (Fin (n + 1)) ℤ) (label : Fin n → Fin l)
    (ha : ∑ i, A i 0 = 0) (ho : ∑ i, (A i 0).toNat = 2) :
    ((6 - l : ℕ) : ℝ) * mixedMoment B A (Fin.cases 0 (Fin.succ ∘ label)) +
      (∑ j : Fin l, mixedMoment B A (Fin.cases j label)) = 0 := by
  let f (r : Fin 7) (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) (s : Coord) : ℝ :=
    (rowFourier (relativeMatrix B r s) ρ (fun i => A i 0) *
      mixedIntegrand B (fun i j => A i j.succ) label r ρ τ).re
  have hs (r : Fin 7) (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) : ∑ s, f r ρ τ s = 0 := by
    simp only [f, ← Complex.re_sum, ← Finset.sum_mul,
      complete_family_row_order_two B hB r ρ (fun i => A i 0) ha ho, zero_mul, Complex.zero_re]
  have hnew (r : Fin 7) (ρ : Fin p ↪ Coord) (τ : Fin (l + 1) ↪ Coord) :
      f r ρ (Sampling.dropFirst τ) (τ 0) =
        (mixedIntegrand B A (Fin.cases 0 (Fin.succ ∘ label)) r ρ τ).re := by
    simp only [f, mixedIntegrand, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Function.comp_apply, Sampling.dropFirst_apply]
  have hold (r : Fin 7) (ρ : Fin p ↪ Coord) (τ : Fin l ↪ Coord) (j : Fin l) :
      f r ρ τ (τ j) = (mixedIntegrand B A (Fin.cases j label) r ρ τ).re := by
    simp only [f, mixedIntegrand, Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
  have hc (r : Fin 7) (ρ : Fin p ↪ Coord) :
      ((6 - l : ℕ) : ℝ) * average (fun τ : Fin (l + 1) ↪ Coord =>
        (mixedIntegrand B A (Fin.cases 0 (Fin.succ ∘ label)) r ρ τ).re) +
      (∑ j : Fin l, average (fun τ : Fin l ↪ Coord =>
        (mixedIntegrand B A (Fin.cases j label) r ρ τ).re)) = 0 := by
    have h := Sampling.average_contraction hl (f r ρ) (hs r ρ)
    simpa only [hnew, hold] using h
  calc
    _ = average (fun r : Fin 7 => average (fun ρ : Fin p ↪ Coord =>
      ((6 - l : ℕ) : ℝ) * average (fun τ : Fin (l + 1) ↪ Coord =>
        (mixedIntegrand B A (Fin.cases 0 (Fin.succ ∘ label)) r ρ τ).re) +
      (∑ j : Fin l, average (fun τ : Fin l ↪ Coord =>
        (mixedIntegrand B A (Fin.cases j label) r ρ τ).re)))) := by
      simp only [average_add, average_mul, average_sum, mixedMoment]
    _ = 0 := by simp only [hc, average_zero]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedLabelEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6

/-- Injective renaming, including adding unused labels, preserves the moment. -/
theorem mixedMoment_label_embedding {p n l k : ℕ} (hk : k ≤ 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (e : Fin l ↪ Fin k) (label : Fin n → Fin l) :
    mixedMoment B A (e ∘ label) = mixedMoment B A label := by
  have hcard : l ≤ k := by
    simpa using Fintype.card_le_of_injective e e.injective
  induction k generalizing l with
  | zero =>
      have hl : l = 0 := Nat.eq_zero_of_le_zero hcard
      subst l
      have he : e ∘ label = label := funext fun j => Fin.elim0 (label j)
      rw [he]
  | succ k ih =>
      by_cases hl : l = k + 1
      · subst l
        let σ : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective e
          ⟨e.injective, Finite.surjective_of_injective e.injective⟩
        exact mixedMoment_label_permutation B A label σ
      · have hlk : l ≤ k := by omega
        let f : Fin l ↪ Fin k := Fin.castLEEmb hlk
        obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
          (fun i => (f i).succ) e (fun _ _ h => f.injective (Fin.succ_inj.mp h)) e.injective
        have he : e ∘ label = σ ∘ (Fin.succ ∘ (f ∘ label)) := by
          funext j
          exact (hσ (label j)).symm
        rw [he, mixedMoment_label_permutation,
          mixedMoment_unused_first_label (show k < 6 by omega)]
        exact ih (by omega) f label hlk

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedMoments_MixedShifts
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem sampledMatrix_isHadamard (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (ρ : Coord ↪ Coord) (s : Coord) : IsHadamard (sampledMatrix B r ρ s) := by
  let e : Equiv.Perm Coord := Equiv.ofBijective ρ
    ⟨ρ.injective, Finite.surjective_of_injective ρ.injective⟩
  exact (relativeMatrix_isHadamard B hB r s).permutations e (Equiv.refl Coord)

theorem sampledMatrix_cross (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (r : Fin 7) (ρ : Coord ↪ Coord) (s t : Coord) (hst : s ≠ t) (k l : Coord) :
    Complex.normSq (∑ i, sampledMatrix B r ρ s i k * conj (sampledMatrix B r ρ t i l)) = 6 := by
  let e : Equiv.Perm Coord := Equiv.ofBijective ρ
    ⟨ρ.injective, Finite.surjective_of_injective ρ.injective⟩
  change Complex.normSq (∑ i, relativeMatrix B r s (e i) k * conj (relativeMatrix B r t (e i) l)) = 6
  rw [Equiv.sum_comp e (fun i => relativeMatrix B r s i k * conj (relativeMatrix B r t i l))]
  exact relativeMatrix_cross B hB r s t hst k l

theorem mixedIntegrand_three {l : ℕ} (B : Fin 7 → Basis) (a b c : Charge)
    (s t u : Fin l) (r : Fin 7) (ρ : Coord ↪ Coord) (τ : Fin l ↪ Coord) :
    mixedIntegrand B (tripleCharges a b c) ![s, t, u] r ρ τ =
      g (sampledMatrix B r ρ (τ s)) a * g (sampledMatrix B r ρ (τ t)) b *
        g (sampledMatrix B r ρ (τ u)) c := by
  simp [mixedIntegrand, tripleCharges, Fin.prod_univ_succ, rowFourier, g, character,
    sampledMatrix, mul_assoc]

theorem average_finset_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : ι → κ → ℝ) :
    average (fun i => ∑ k ∈ s, f i k) = ∑ k ∈ s, average (fun i => f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih => simp only [Finset.sum_insert hk, average_add, ih]

theorem average_offDiagSum {ι : Type*} [Fintype ι] (f : ι → Coord → Coord → ℝ) :
    average (fun k => offDiagSum (f k)) = offDiagSum (fun i j => average (fun k => f k i j)) := by
  simp only [offDiagSum, average_sum, average_finset_sum]

theorem mixedMoment_different {l : ℕ} (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (a b c : Charge) (s t u : Fin l) (hst : s ≠ t) :
    offDiagSum (fun i j =>
      mixedMoment B (tripleCharges (a + difference i j) (b + difference j i) c) ![s, t, u]) = 0 := by
  simp only [mixedMoment, ← average_offDiagSum]
  have hz (r : Fin 7) (ρ : Coord ↪ Coord) (τ : Fin l ↪ Coord) :
      offDiagSum (fun i j =>
        (mixedIntegrand B (tripleCharges (a + difference i j) (b + difference j i) c)
          ![s, t, u] r ρ τ).re) = 0 := by
    simp only [mixedIntegrand_three, offDiagSum, ← Complex.re_sum, ← Finset.sum_mul]
    change (offDiagSum (fun i j =>
      g (sampledMatrix B r ρ (τ s)) (a + difference i j) *
        g (sampledMatrix B r ρ (τ t)) (b + difference j i)) *
          g (sampledMatrix B r ρ (τ u)) c).re = 0
    rw [different_matrices_identity (sampledMatrix_isHadamard B hB r ρ _)
      (sampledMatrix_isHadamard B hB r ρ _)
      (sampledMatrix_cross B hB r ρ _ _ (fun h => hst (τ.injective h))) a b]
    simp
  simp only [hz, average_zero]

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_SmallPartitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.EqualityPatterns

theorem pattern3_0 {B : Type*} (f : Fin 3 → B)
    (h10 : f 1 = f 0)
    (_h20 : f 2 = f 0)
    (h21 : f 2 = f 1)
    : ∀ i j, family3.label 0 i = family3.label 0 j ↔ f i = f j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [family3, label3, raw3, blocks3, eq_comm]

theorem pattern3_1 {B : Type*} (f : Fin 3 → B)
    (h10 : f 1 = f 0)
    (h20 : f 2 ≠ f 0)
    (_h21 : f 2 ≠ f 1)
    : ∀ i j, family3.label 1 i = family3.label 1 j ↔ f i = f j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [family3, label3, raw3, blocks3, eq_comm]

theorem pattern3_2 {B : Type*} (f : Fin 3 → B)
    (_h10 : f 1 ≠ f 0)
    (h20 : f 2 = f 0)
    (h21 : f 2 ≠ f 1)
    : ∀ i j, family3.label 2 i = family3.label 2 j ↔ f i = f j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [family3, label3, raw3, blocks3, eq_comm]

theorem pattern3_3 {B : Type*} (f : Fin 3 → B)
    (h10 : f 1 ≠ f 0)
    (_h20 : f 2 ≠ f 0)
    (h21 : f 2 = f 1)
    : ∀ i j, family3.label 3 i = family3.label 3 j ↔ f i = f j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [family3, label3, raw3, blocks3, eq_comm]

theorem pattern3_4 {B : Type*} (f : Fin 3 → B)
    (h10 : f 1 ≠ f 0)
    (h20 : f 2 ≠ f 0)
    (h21 : f 2 ≠ f 1)
    : ∀ i j, family3.label 4 i = family3.label 4 j ↔ f i = f j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp_all [family3, label3, raw3, blocks3, eq_comm] <;> grind

theorem covers3 {B : Type*} (f : Fin 3 → B) :
    ∃ p, ∀ i j, (family3.label p i = family3.label p j ↔ f i = f j) := by
  classical
  by_cases h10 : f 1 = f 0
  ·
    by_cases h20 : f 2 = f 0
    ·
      refine ⟨0, ?_⟩
      apply pattern3_0 f <;> simp_all [eq_comm]
    ·
      refine ⟨1, ?_⟩
      apply pattern3_1 f <;> simp_all [eq_comm]
  ·
    by_cases h20 : f 2 = f 0
    ·
      refine ⟨2, ?_⟩
      apply pattern3_2 f <;> simp_all [eq_comm]
    ·
      by_cases h21 : f 2 = f 1
      ·
        refine ⟨3, ?_⟩
        apply pattern3_3 f <;> simp_all [eq_comm]
      ·
        refine ⟨4, ?_⟩
        apply pattern3_4 f <;> simp_all [eq_comm]

end MUB6.EqualityPatterns

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_NormalizedPartitions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

namespace MUB6

theorem inverse_six_pow_real (n : ℕ) :
    (6 : ℂ)⁻¹ ^ n = (((6 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by
  simp

theorem partition_integrand {p n : ℕ} {P : Type*} [Fintype P]
    {H : CMatrix} (hH : IsHadamard H) (A : Matrix (Fin p) (Fin n) ℤ)
    (ρ : Fin p ↪ Coord) (F : EqualityPatterns.Family (Fin n) P)
    (cover : ∀ f : Fin n → Coord, ∃ s, ∀ i j,
      F.label s i = F.label s j ↔ f i = f j) :
    ((∏ j, rowFourier H ρ (fun i => A i j)).re +
      (∏ j, rowFourier H.transpose ρ (fun i => A i j)).re) / 2 =
      (6 : ℝ)⁻¹ ^ n * ∑ s, ∑ κ : Fin (F.blocks s) ↪ Coord,
        ((exponentMonomial H (groupedColumns A (F.label s)) ρ κ).re +
          (exponentMonomial H.transpose (groupedColumns A (F.label s)) ρ κ).re) / 2 := by
  rw [rowFourier_partition_expand hH A ρ F cover,
    rowFourier_partition_expand hH.transpose A ρ F cover, inverse_six_pow_real]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  ring

theorem average_injection_sum {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin q) ℤ) :
    average (fun ρ : Fin p ↪ Coord => ∑ κ : Fin q ↪ Coord,
      ((exponentMonomial H A ρ κ).re +
        (exponentMonomial H.transpose A ρ κ).re) / 2) =
      (Fintype.card (Fin q ↪ Coord) : ℝ) * injectiveMoment H A := by
  have he (ρ : Fin p ↪ Coord) := sum_eq_card_mul_average
    (fun κ : Fin q ↪ Coord =>
      ((exponentMonomial H A ρ κ).re +
        (exponentMonomial H.transpose A ρ κ).re) / 2)
  simp_rw [he]
  rw [average_mul, ← injectiveMoment_iterated H A]

/-- The normalized equality-pattern expansion. For k blocks the coefficient
is `card (Fin k ↪ Fin 6) / 6^n`, exactly `(6)_k / 6^n` in the source. -/
theorem averagedRowProducts_partition {p n : ℕ} {P : Type*} [Fintype P]
    {H : CMatrix} (hH : IsHadamard H) (A : Matrix (Fin p) (Fin n) ℤ)
    (F : EqualityPatterns.Family (Fin n) P)
    (cover : ∀ f : Fin n → Coord, ∃ s, ∀ i j,
      F.label s i = F.label s j ↔ f i = f j) :
    averagedRowProducts H A =
      ∑ s, ((Fintype.card (Fin (F.blocks s) ↪ Coord) : ℝ) / 6 ^ n) *
        injectiveMoment H (groupedColumns A (F.label s)) := by
  unfold averagedRowProducts
  simp_rw [partition_integrand hH A _ F cover]
  rw [average_mul, average_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [average_injection_sum H (groupedColumns A (F.label s))]
  simp only [div_eq_mul_inv, inv_pow]
  ring

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_OrderedPairs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem familyAverage_add (B : Fin 7 → Basis) (F G : CMatrix → ℝ) :
    familyAverage B (fun H => F H + G H) = familyAverage B F + familyAverage B G := by
  simp only [familyAverage, average_add]

theorem familyAverage_mul (B : Fin 7 → Basis) (c : ℝ) (F : CMatrix → ℝ) :
    familyAverage B (fun H => c * F H) = c * familyAverage B F := by
  simp only [familyAverage, average_mul]

theorem relativeMatrix_reverse (B : Fin 7 → Basis) (p : Fin 7 × Coord) :
    relativeMatrix B (reversePair p).1 (reversePair p).2 =
      (relativeMatrix B p.1 p.2).conjTranspose := by
  simp only [relativeMatrix, reversePair, Fin.succAbove_succAbove_predAbove]
  exact transition_reverse _ _

theorem familyAverage_transpose (B : Fin 7 → Basis) (F : CMatrix → ℝ)
    (hF : ∀ H, F (fun i j => conj (H i j)) = F H) :
    familyAverage B (fun H => F H.transpose) = familyAverage B F := by
  change (average (fun r : Fin 7 => average (fun s : Coord => F ((relativeMatrix B r s).transpose)))) =
    average (fun r : Fin 7 => average (fun s : Coord => F (relativeMatrix B r s)))
  rw [← average_prod (fun p : Fin 7 × Coord => F ((relativeMatrix B p.1 p.2).transpose)),
    ← average_prod (fun p : Fin 7 × Coord => F (relativeMatrix B p.1 p.2))]
  have h (p : Fin 7 × Coord) :
      F ((relativeMatrix B p.1 p.2).transpose) =
        F (relativeMatrix B (reversePair p).1 (reversePair p).2) := by
    rw [relativeMatrix_reverse]
    exact (hF ((relativeMatrix B p.1 p.2).transpose)).symm
  simp_rw [h]
  exact average_equiv reversePairEquiv (fun p => F (relativeMatrix B p.1 p.2))

theorem rowFourier_conjugate {p : ℕ} (H : CMatrix) (ρ : Fin p ↪ Coord) (a : Fin p → ℤ) :
    rowFourier (fun i j => conj (H i j)) ρ a = conj (rowFourier H ρ a) := by
  simp only [rowFourier, map_mul, map_sum, map_prod, map_zpow₀, map_inv₀, map_ofNat]

theorem unorientedRowProducts_conjugate {p n : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin n) ℤ) :
    unorientedRowProducts (fun i j => conj (H i j)) A = unorientedRowProducts H A := by
  apply average_congr
  intro ρ
  simp only [rowFourier_conjugate, ← map_prod, Complex.conj_re]

theorem averagedRowProducts_split {p n : ℕ} (H : CMatrix)
    (A : Matrix (Fin p) (Fin n) ℤ) :
    averagedRowProducts H A =
      (1 / 2 : ℝ) * unorientedRowProducts H A +
        (1 / 2 : ℝ) * unorientedRowProducts H.transpose A := by
  have h (ρ : Fin p ↪ Coord) :
      ((∏ j, rowFourier H ρ (fun i => A i j)).re +
        (∏ j, rowFourier H.transpose ρ (fun i => A i j)).re) / 2 =
      (1 / 2 : ℝ) * (∏ j, rowFourier H ρ (fun i => A i j)).re +
        (1 / 2 : ℝ) * (∏ j, rowFourier H.transpose ρ (fun i => A i j)).re := by ring
  simp only [averagedRowProducts, h, average_add, average_mul, unorientedRowProducts]

theorem familyAverage_averagedRowProducts {p n : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) :
    familyAverage B (fun H => averagedRowProducts H A) =
      familyAverage B (fun H => unorientedRowProducts H A) := by
  simp only [averagedRowProducts_split, familyAverage_add, familyAverage_mul]
  rw [familyAverage_transpose B (fun H => unorientedRowProducts H A)
    (fun H => unorientedRowProducts_conjugate H A)]
  ring

theorem mixedMoment_single_label {p n : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) :
    mixedMoment B A (fun _ => (0 : Fin 1)) =
      familyAverage B (fun H => unorientedRowProducts H A) := by
  apply average_congr
  intro r
  have h (ρ : Fin p ↪ Coord) :
      average (fun τ : Fin 1 ↪ Coord =>
        (mixedIntegrand B A (fun _ => (0 : Fin 1)) r ρ τ).re) =
      average (fun s : Coord => (∏ j, rowFourier (relativeMatrix B r s) ρ (fun i => A i j)).re) := by
    exact average_equiv singletonEmbeddingEquiv
      (fun s => (∏ j, rowFourier (relativeMatrix B r s) ρ (fun i => A i j)).re)
  simp_rw [h]
  exact average_comm _

/-- Single-label mixed moments expand into the manuscript's transpose-averaged
pair moments with the exact falling-factorial weights. -/
theorem mixedMoment_single_label_partition {p n : ℕ} {P : Type*} [Fintype P]
    (B : Fin 7 → Basis) (hB : IsMUBFamily B) (A : Matrix (Fin p) (Fin n) ℤ)
    (F : EqualityPatterns.Family (Fin n) P)
    (cover : ∀ f : Fin n → Coord, ∃ s, ∀ i j,
      F.label s i = F.label s j ↔ f i = f j) :
    mixedMoment B A (fun _ => (0 : Fin 1)) =
      ∑ s, ((Fintype.card (Fin (F.blocks s) ↪ Coord) : ℝ) / 6 ^ n) *
        familyPairMoment B (groupedColumns A (F.label s)) := by
  rw [mixedMoment_single_label, ← familyAverage_averagedRowProducts]
  unfold familyAverage
  simp_rw [averagedRowProducts_partition (relativeMatrix_isHadamard B hB _ _) A F cover,
    average_sum, average_mul]
  rfl

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Sound rules for mixed certificate normalization

Generated witnesses may only permute rows or factors, negate all charges,
remove zero rows or factors, and injectively rename labels. The equalities
here justify those operations for the actual finite mixed moments.
-/

noncomputable section
open scoped BigOperators

namespace MUB6.Certificate.MixedSemantics

theorem permute {p n l : ℕ} (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin l)
    (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin n)) :
    mixedMoment B A label = mixedMoment B (fun i j => A (ρ i) (σ j)) (label ∘ σ) := by
  rw [mixedMoment_factor_permutation B (fun i j => A (ρ i) j) label σ,
    mixedMoment_row_permutation]

theorem delete_zero_row {p n l : ℕ} (hp : p < 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin (p + 1)) (Fin n) ℤ) (label : Fin n → Fin l)
    (ρ : Equiv.Perm (Fin (p + 1))) (hz : ∀ j, A (ρ 0) j = 0) :
    mixedMoment B A label = mixedMoment B (fun i j => A (ρ i.succ) j) label := by
  rw [← mixedMoment_row_permutation B A label ρ]
  exact mixedMoment_zero_first_row hp B _ label hz

theorem rename_labels {p n l k : ℕ} (hk : k ≤ 6) (B : Fin 7 → Basis)
    (A : Matrix (Fin p) (Fin n) ℤ) (label : Fin n → Fin k)
    (small : Fin n → Fin l) (e : Fin l ↪ Fin k) (h : label = e ∘ small) :
    mixedMoment B A label = mixedMoment B A small := by
  rw [h]
  exact mixedMoment_label_embedding hk B A e small

theorem singleton_first {p n l : ℕ} (hl : l < 6)
    (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (A : Matrix (Fin p) (Fin (n + 1)) ℤ) (label : Fin n → Fin l)
    (ha : ∑ i, A i 0 = 0) (ho : ∑ i, (A i 0).toNat = 2) :
    mixedMoment B A (Fin.cases 0 (Fin.succ ∘ label)) =
      - (((6 - l : ℕ) : ℝ)⁻¹) * ∑ j : Fin l, mixedMoment B A (Fin.cases j label) := by
  have h := mixedMoment_singleton_first hl B hB A label ha ho
  have hd : ((6 - l : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hl)
  apply (eq_neg_iff_add_eq_zero).2 at h
  have heq := congrArg (fun x : ℝ => ((6 - l : ℕ) : ℝ)⁻¹ * x) h
  simpa only [← mul_assoc, inv_mul_cancel₀ hd, one_mul, mul_neg, neg_mul] using heq

end MUB6.Certificate.MixedSemantics

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Canonical1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem canonical158 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw158 raw158Labels = mixedMoment B node1444 node1444Labels := by
  calc
    mixedMoment B raw158 raw158Labels = mixedMoment B raw158step0 raw158step0Labels := by
      have ha : raw158step0 = (fun i j => raw158 (permutation8 i) (permutation5 j)) := by apply Matrix.ext; unfold raw158step0 raw158; decide +kernel
      have hl : raw158step0Labels = raw158Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw158 raw158Labels permutation8 permutation5
    mixedMoment B raw158step0 raw158step0Labels = mixedMoment B raw158step1 raw158step1Labels := by
      have ha : raw158step1 = raw158step0 := by apply Matrix.ext; unfold raw158step1 raw158step0; decide +kernel
      have hl : raw158step0Labels = labelEmbedding1 ∘ raw158step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw158step0 raw158step0Labels raw158step1Labels labelEmbedding1 hl
    _ = mixedMoment B node1444 node1444Labels := by rfl

theorem canonical159 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw159 raw159Labels = mixedMoment B node106 node106Labels := by
  calc
    mixedMoment B raw159 raw159Labels = mixedMoment B raw159step0 raw159step0Labels := by
      have ha : raw159step0 = (fun i j => raw159 (permutation10 i) (permutation4 j)) := by apply Matrix.ext; unfold raw159step0 raw159; decide +kernel
      have hl : raw159step0Labels = raw159Labels ∘ permutation4 := by decide +kernel
      rw [ha, hl]
      exact permute B raw159 raw159Labels permutation10 permutation4
    _ = mixedMoment B node106 node106Labels := by rfl

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Canonical2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem canonical330 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw330 raw330Labels = mixedMoment B node2968 node2968Labels := by
  calc
    mixedMoment B raw330 raw330Labels = mixedMoment B raw330step0 raw330step0Labels := by
      have ha : raw330step0 = (fun i j => raw330 (permutation8 i) (permutation5 j)) := by apply Matrix.ext; unfold raw330step0 raw330; decide +kernel
      have hl : raw330step0Labels = raw330Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw330 raw330Labels permutation8 permutation5
    mixedMoment B raw330step0 raw330step0Labels = mixedMoment B raw330step1 raw330step1Labels := by
      have ha : raw330step1 = raw330step0 := by apply Matrix.ext; unfold raw330step1 raw330step0; decide +kernel
      have hl : raw330step0Labels = labelEmbedding1 ∘ raw330step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw330step0 raw330step0Labels raw330step1Labels labelEmbedding1 hl
    _ = mixedMoment B node2968 node2968Labels := by rfl

theorem canonical331 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw331 raw331Labels = mixedMoment B node343 node343Labels := by
  calc
    mixedMoment B raw331 raw331Labels = mixedMoment B raw331step0 raw331step0Labels := by
      have ha : raw331step0 = (fun i j => raw331 (permutation9 i) (permutation4 j)) := by apply Matrix.ext; unfold raw331step0 raw331; decide +kernel
      have hl : raw331step0Labels = raw331Labels ∘ permutation4 := by decide +kernel
      rw [ha, hl]
      exact permute B raw331 raw331Labels permutation9 permutation4
    _ = mixedMoment B node343 node343Labels := by rfl

theorem canonical374 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw374 raw374Labels = mixedMoment B node3095 node3095Labels := by
  calc
    mixedMoment B raw374 raw374Labels = mixedMoment B raw374step0 raw374step0Labels := by
      have ha : raw374step0 = (fun i j => raw374 (permutation8 i) (permutation5 j)) := by apply Matrix.ext; unfold raw374step0 raw374; decide +kernel
      have hl : raw374step0Labels = raw374Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw374 raw374Labels permutation8 permutation5
    mixedMoment B raw374step0 raw374step0Labels = mixedMoment B raw374step1 raw374step1Labels := by
      have ha : raw374step1 = raw374step0 := by apply Matrix.ext; unfold raw374step1 raw374step0; decide +kernel
      have hl : raw374step0Labels = labelEmbedding1 ∘ raw374step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw374step0 raw374step0Labels raw374step1Labels labelEmbedding1 hl
    _ = mixedMoment B node3095 node3095Labels := by rfl

theorem canonical375 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw375 raw375Labels = mixedMoment B node237 node237Labels := by
  calc
    mixedMoment B raw375 raw375Labels = mixedMoment B raw375step0 raw375step0Labels := by
      have ha : raw375step0 = (fun i j => raw375 (permutation29 i) (permutation6 j)) := by apply Matrix.ext; unfold raw375step0 raw375; decide +kernel
      have hl : raw375step0Labels = raw375Labels ∘ permutation6 := by decide +kernel
      rw [ha, hl]
      exact permute B raw375 raw375Labels permutation29 permutation6
    _ = mixedMoment B node237 node237Labels := by rfl

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Canonical243
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem canonical31109 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31109 raw31109Labels = mixedMoment B node2968 node2968Labels := by
  calc
    mixedMoment B raw31109 raw31109Labels = mixedMoment B raw31109step0 raw31109step0Labels := by
      have hz : ∀ j, raw31109 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31109step0 = (fun i j => raw31109 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31109step0 raw31109; decide +kernel
      have hl : raw31109step0Labels = raw31109Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31109 raw31109Labels permutation434 hz
    mixedMoment B raw31109step0 raw31109step0Labels = mixedMoment B raw31109step1 raw31109step1Labels := by
      have hz : ∀ j, raw31109step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31109step1 = (fun i j => raw31109step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31109step1 raw31109step0; decide +kernel
      have hl : raw31109step1Labels = raw31109step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31109step0 raw31109step0Labels permutation80 hz
    mixedMoment B raw31109step1 raw31109step1Labels = mixedMoment B raw31109step2 raw31109step2Labels := by
      have ha : raw31109step2 = (fun i j => raw31109step1 (permutation8 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31109step2 raw31109step1; decide +kernel
      have hl : raw31109step2Labels = raw31109step1Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31109step1 raw31109step1Labels permutation8 permutation7
    mixedMoment B raw31109step2 raw31109step2Labels = mixedMoment B raw31109step3 raw31109step3Labels := by
      have ha : raw31109step3 = raw31109step2 := by apply Matrix.ext; unfold raw31109step3 raw31109step2; decide +kernel
      have hl : raw31109step2Labels = labelEmbedding1 ∘ raw31109step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31109step2 raw31109step2Labels raw31109step3Labels labelEmbedding1 hl
    _ = mixedMoment B node2968 node2968Labels := by rfl

theorem canonical31110 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31110 raw31110Labels = mixedMoment B node2867 node2867Labels := by
  calc
    mixedMoment B raw31110 raw31110Labels = mixedMoment B raw31110step0 raw31110step0Labels := by
      have hz : ∀ j, raw31110 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31110step0 = (fun i j => raw31110 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31110step0 raw31110; decide +kernel
      have hl : raw31110step0Labels = raw31110Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31110 raw31110Labels permutation434 hz
    mixedMoment B raw31110step0 raw31110step0Labels = mixedMoment B raw31110step1 raw31110step1Labels := by
      have ha : raw31110step1 = (fun i j => raw31110step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31110step1 raw31110step0; decide +kernel
      have hl : raw31110step1Labels = raw31110step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31110step0 raw31110step0Labels permutation32 permutation7
    mixedMoment B raw31110step1 raw31110step1Labels = mixedMoment B raw31110step2 raw31110step2Labels := by
      have ha : raw31110step2 = raw31110step1 := by apply Matrix.ext; unfold raw31110step2 raw31110step1; decide +kernel
      have hl : raw31110step1Labels = labelEmbedding1 ∘ raw31110step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31110step1 raw31110step1Labels raw31110step2Labels labelEmbedding1 hl
    _ = mixedMoment B node2867 node2867Labels := by rfl

theorem canonical31111 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31111 raw31111Labels = mixedMoment B node2867 node2867Labels := by
  calc
    mixedMoment B raw31111 raw31111Labels = mixedMoment B raw31111step0 raw31111step0Labels := by
      have hz : ∀ j, raw31111 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31111step0 = (fun i j => raw31111 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31111step0 raw31111; decide +kernel
      have hl : raw31111step0Labels = raw31111Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31111 raw31111Labels permutation346 hz
    mixedMoment B raw31111step0 raw31111step0Labels = mixedMoment B raw31111step1 raw31111step1Labels := by
      have ha : raw31111step1 = (fun i j => raw31111step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31111step1 raw31111step0; decide +kernel
      have hl : raw31111step1Labels = raw31111step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31111step0 raw31111step0Labels permutation32 permutation7
    mixedMoment B raw31111step1 raw31111step1Labels = mixedMoment B raw31111step2 raw31111step2Labels := by
      have ha : raw31111step2 = raw31111step1 := by apply Matrix.ext; unfold raw31111step2 raw31111step1; decide +kernel
      have hl : raw31111step1Labels = labelEmbedding1 ∘ raw31111step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31111step1 raw31111step1Labels raw31111step2Labels labelEmbedding1 hl
    _ = mixedMoment B node2867 node2867Labels := by rfl

theorem canonical31112 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31112 raw31112Labels = mixedMoment B node2889 node2889Labels := by
  calc
    mixedMoment B raw31112 raw31112Labels = mixedMoment B raw31112step0 raw31112step0Labels := by
      have hz : ∀ j, raw31112 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31112step0 = (fun i j => raw31112 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31112step0 raw31112; decide +kernel
      have hl : raw31112step0Labels = raw31112Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31112 raw31112Labels permutation434 hz
    mixedMoment B raw31112step0 raw31112step0Labels = mixedMoment B raw31112step1 raw31112step1Labels := by
      have hz : ∀ j, raw31112step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31112step1 = (fun i j => raw31112step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31112step1 raw31112step0; decide +kernel
      have hl : raw31112step1Labels = raw31112step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31112step0 raw31112step0Labels permutation80 hz
    mixedMoment B raw31112step1 raw31112step1Labels = mixedMoment B raw31112step2 raw31112step2Labels := by
      have ha : raw31112step2 = (fun i j => raw31112step1 (permutation8 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31112step2 raw31112step1; decide +kernel
      have hl : raw31112step2Labels = raw31112step1Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31112step1 raw31112step1Labels permutation8 permutation7
    mixedMoment B raw31112step2 raw31112step2Labels = mixedMoment B raw31112step3 raw31112step3Labels := by
      have ha : raw31112step3 = raw31112step2 := by apply Matrix.ext; unfold raw31112step3 raw31112step2; decide +kernel
      have hl : raw31112step2Labels = labelEmbedding1 ∘ raw31112step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31112step2 raw31112step2Labels raw31112step3Labels labelEmbedding1 hl
    _ = mixedMoment B node2889 node2889Labels := by rfl

theorem canonical31113 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31113 raw31113Labels = mixedMoment B node2888 node2888Labels := by
  calc
    mixedMoment B raw31113 raw31113Labels = mixedMoment B raw31113step0 raw31113step0Labels := by
      have hz : ∀ j, raw31113 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31113step0 = (fun i j => raw31113 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31113step0 raw31113; decide +kernel
      have hl : raw31113step0Labels = raw31113Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31113 raw31113Labels permutation434 hz
    mixedMoment B raw31113step0 raw31113step0Labels = mixedMoment B raw31113step1 raw31113step1Labels := by
      have hz : ∀ j, raw31113step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31113step1 = (fun i j => raw31113step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31113step1 raw31113step0; decide +kernel
      have hl : raw31113step1Labels = raw31113step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31113step0 raw31113step0Labels permutation80 hz
    mixedMoment B raw31113step1 raw31113step1Labels = mixedMoment B raw31113step2 raw31113step2Labels := by
      have ha : raw31113step2 = (fun i j => raw31113step1 (permutation8 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31113step2 raw31113step1; decide +kernel
      have hl : raw31113step2Labels = raw31113step1Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31113step1 raw31113step1Labels permutation8 permutation7
    mixedMoment B raw31113step2 raw31113step2Labels = mixedMoment B raw31113step3 raw31113step3Labels := by
      have ha : raw31113step3 = raw31113step2 := by apply Matrix.ext; unfold raw31113step3 raw31113step2; decide +kernel
      have hl : raw31113step2Labels = labelEmbedding1 ∘ raw31113step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31113step2 raw31113step2Labels raw31113step3Labels labelEmbedding1 hl
    _ = mixedMoment B node2888 node2888Labels := by rfl

theorem canonical31114 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31114 raw31114Labels = mixedMoment B node1374 node1374Labels := by
  calc
    mixedMoment B raw31114 raw31114Labels = mixedMoment B raw31114step0 raw31114step0Labels := by
      have hz : ∀ j, raw31114 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31114step0 = (fun i j => raw31114 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31114step0 raw31114; decide +kernel
      have hl : raw31114step0Labels = raw31114Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31114 raw31114Labels permutation434 hz
    mixedMoment B raw31114step0 raw31114step0Labels = mixedMoment B raw31114step1 raw31114step1Labels := by
      have hz : ∀ j, raw31114step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31114step1 = (fun i j => raw31114step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31114step1 raw31114step0; decide +kernel
      have hl : raw31114step1Labels = raw31114step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31114step0 raw31114step0Labels permutation80 hz
    mixedMoment B raw31114step1 raw31114step1Labels = mixedMoment B raw31114step2 raw31114step2Labels := by
      have ha : raw31114step2 = (fun i j => raw31114step1 (permutation13 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31114step2 raw31114step1; decide +kernel
      have hl : raw31114step2Labels = raw31114step1Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31114step1 raw31114step1Labels permutation13 permutation5
    mixedMoment B raw31114step2 raw31114step2Labels = mixedMoment B raw31114step3 raw31114step3Labels := by
      have ha : raw31114step3 = -raw31114step2 := by apply Matrix.ext; change ∀ i j, raw31114step3 i j = -(raw31114step2 i j); unfold raw31114step3 raw31114step2; decide +kernel
      have hl : raw31114step3Labels = raw31114step2Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31114step3 raw31114step3Labels = mixedMoment B raw31114step4 raw31114step4Labels := by
      have ha : raw31114step4 = raw31114step3 := by apply Matrix.ext; unfold raw31114step4 raw31114step3; decide +kernel
      have hl : raw31114step3Labels = labelEmbedding1 ∘ raw31114step4Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31114step3 raw31114step3Labels raw31114step4Labels labelEmbedding1 hl
    _ = mixedMoment B node1374 node1374Labels := by rfl

theorem canonical31115 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31115 raw31115Labels = mixedMoment B node3151 node3151Labels := by
  calc
    mixedMoment B raw31115 raw31115Labels = mixedMoment B raw31115step0 raw31115step0Labels := by
      have hz : ∀ j, raw31115 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31115step0 = (fun i j => raw31115 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31115step0 raw31115; decide +kernel
      have hl : raw31115step0Labels = raw31115Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31115 raw31115Labels permutation434 hz
    mixedMoment B raw31115step0 raw31115step0Labels = mixedMoment B raw31115step1 raw31115step1Labels := by
      have ha : raw31115step1 = (fun i j => raw31115step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31115step1 raw31115step0; decide +kernel
      have hl : raw31115step1Labels = raw31115step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31115step0 raw31115step0Labels permutation32 permutation7
    mixedMoment B raw31115step1 raw31115step1Labels = mixedMoment B raw31115step2 raw31115step2Labels := by
      have ha : raw31115step2 = raw31115step1 := by apply Matrix.ext; unfold raw31115step2 raw31115step1; decide +kernel
      have hl : raw31115step1Labels = labelEmbedding1 ∘ raw31115step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31115step1 raw31115step1Labels raw31115step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3151 node3151Labels := by rfl

theorem canonical31116 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31116 raw31116Labels = mixedMoment B node3151 node3151Labels := by
  calc
    mixedMoment B raw31116 raw31116Labels = mixedMoment B raw31116step0 raw31116step0Labels := by
      have hz : ∀ j, raw31116 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31116step0 = (fun i j => raw31116 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31116step0 raw31116; decide +kernel
      have hl : raw31116step0Labels = raw31116Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31116 raw31116Labels permutation346 hz
    mixedMoment B raw31116step0 raw31116step0Labels = mixedMoment B raw31116step1 raw31116step1Labels := by
      have ha : raw31116step1 = (fun i j => raw31116step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31116step1 raw31116step0; decide +kernel
      have hl : raw31116step1Labels = raw31116step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31116step0 raw31116step0Labels permutation32 permutation7
    mixedMoment B raw31116step1 raw31116step1Labels = mixedMoment B raw31116step2 raw31116step2Labels := by
      have ha : raw31116step2 = raw31116step1 := by apply Matrix.ext; unfold raw31116step2 raw31116step1; decide +kernel
      have hl : raw31116step1Labels = labelEmbedding1 ∘ raw31116step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31116step1 raw31116step1Labels raw31116step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3151 node3151Labels := by rfl

theorem canonical31117 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31117 raw31117Labels = mixedMoment B node3161 node3161Labels := by
  calc
    mixedMoment B raw31117 raw31117Labels = mixedMoment B raw31117step0 raw31117step0Labels := by
      have hz : ∀ j, raw31117 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31117step0 = (fun i j => raw31117 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31117step0 raw31117; decide +kernel
      have hl : raw31117step0Labels = raw31117Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31117 raw31117Labels permutation434 hz
    mixedMoment B raw31117step0 raw31117step0Labels = mixedMoment B raw31117step1 raw31117step1Labels := by
      have hz : ∀ j, raw31117step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31117step1 = (fun i j => raw31117step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31117step1 raw31117step0; decide +kernel
      have hl : raw31117step1Labels = raw31117step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31117step0 raw31117step0Labels permutation80 hz
    mixedMoment B raw31117step1 raw31117step1Labels = mixedMoment B raw31117step2 raw31117step2Labels := by
      have ha : raw31117step2 = (fun i j => raw31117step1 (permutation8 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31117step2 raw31117step1; decide +kernel
      have hl : raw31117step2Labels = raw31117step1Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31117step1 raw31117step1Labels permutation8 permutation7
    mixedMoment B raw31117step2 raw31117step2Labels = mixedMoment B raw31117step3 raw31117step3Labels := by
      have ha : raw31117step3 = raw31117step2 := by apply Matrix.ext; unfold raw31117step3 raw31117step2; decide +kernel
      have hl : raw31117step2Labels = labelEmbedding1 ∘ raw31117step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31117step2 raw31117step2Labels raw31117step3Labels labelEmbedding1 hl
    _ = mixedMoment B node3161 node3161Labels := by rfl

theorem canonical31118 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31118 raw31118Labels = mixedMoment B node3160 node3160Labels := by
  calc
    mixedMoment B raw31118 raw31118Labels = mixedMoment B raw31118step0 raw31118step0Labels := by
      have hz : ∀ j, raw31118 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31118step0 = (fun i j => raw31118 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31118step0 raw31118; decide +kernel
      have hl : raw31118step0Labels = raw31118Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31118 raw31118Labels permutation434 hz
    mixedMoment B raw31118step0 raw31118step0Labels = mixedMoment B raw31118step1 raw31118step1Labels := by
      have hz : ∀ j, raw31118step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31118step1 = (fun i j => raw31118step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31118step1 raw31118step0; decide +kernel
      have hl : raw31118step1Labels = raw31118step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31118step0 raw31118step0Labels permutation80 hz
    mixedMoment B raw31118step1 raw31118step1Labels = mixedMoment B raw31118step2 raw31118step2Labels := by
      have ha : raw31118step2 = (fun i j => raw31118step1 (permutation13 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31118step2 raw31118step1; decide +kernel
      have hl : raw31118step2Labels = raw31118step1Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31118step1 raw31118step1Labels permutation13 permutation5
    mixedMoment B raw31118step2 raw31118step2Labels = mixedMoment B raw31118step3 raw31118step3Labels := by
      have ha : raw31118step3 = -raw31118step2 := by apply Matrix.ext; change ∀ i j, raw31118step3 i j = -(raw31118step2 i j); unfold raw31118step3 raw31118step2; decide +kernel
      have hl : raw31118step3Labels = raw31118step2Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31118step3 raw31118step3Labels = mixedMoment B raw31118step4 raw31118step4Labels := by
      have ha : raw31118step4 = raw31118step3 := by apply Matrix.ext; unfold raw31118step4 raw31118step3; decide +kernel
      have hl : raw31118step3Labels = labelEmbedding1 ∘ raw31118step4Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31118step3 raw31118step3Labels raw31118step4Labels labelEmbedding1 hl
    _ = mixedMoment B node3160 node3160Labels := by rfl

theorem canonical31119 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31119 raw31119Labels = mixedMoment B node1371 node1371Labels := by
  calc
    mixedMoment B raw31119 raw31119Labels = mixedMoment B raw31119step0 raw31119step0Labels := by
      have hz : ∀ j, raw31119 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31119step0 = (fun i j => raw31119 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31119step0 raw31119; decide +kernel
      have hl : raw31119step0Labels = raw31119Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31119 raw31119Labels permutation434 hz
    mixedMoment B raw31119step0 raw31119step0Labels = mixedMoment B raw31119step1 raw31119step1Labels := by
      have ha : raw31119step1 = (fun i j => raw31119step0 (permutation52 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31119step1 raw31119step0; decide +kernel
      have hl : raw31119step1Labels = raw31119step0Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31119step0 raw31119step0Labels permutation52 permutation5
    mixedMoment B raw31119step1 raw31119step1Labels = mixedMoment B raw31119step2 raw31119step2Labels := by
      have ha : raw31119step2 = -raw31119step1 := by apply Matrix.ext; change ∀ i j, raw31119step2 i j = -(raw31119step1 i j); unfold raw31119step2 raw31119step1; decide +kernel
      have hl : raw31119step2Labels = raw31119step1Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31119step2 raw31119step2Labels = mixedMoment B raw31119step3 raw31119step3Labels := by
      have ha : raw31119step3 = raw31119step2 := by apply Matrix.ext; unfold raw31119step3 raw31119step2; decide +kernel
      have hl : raw31119step2Labels = labelEmbedding1 ∘ raw31119step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31119step2 raw31119step2Labels raw31119step3Labels labelEmbedding1 hl
    _ = mixedMoment B node1371 node1371Labels := by rfl

theorem canonical31120 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31120 raw31120Labels = mixedMoment B node3206 node3206Labels := by
  calc
    mixedMoment B raw31120 raw31120Labels = mixedMoment B raw31120step0 raw31120step0Labels := by
      have hz : ∀ j, raw31120 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31120step0 = (fun i j => raw31120 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31120step0 raw31120; decide +kernel
      have hl : raw31120step0Labels = raw31120Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31120 raw31120Labels permutation434 hz
    mixedMoment B raw31120step0 raw31120step0Labels = mixedMoment B raw31120step1 raw31120step1Labels := by
      have ha : raw31120step1 = (fun i j => raw31120step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31120step1 raw31120step0; decide +kernel
      have hl : raw31120step1Labels = raw31120step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31120step0 raw31120step0Labels permutation32 permutation7
    mixedMoment B raw31120step1 raw31120step1Labels = mixedMoment B raw31120step2 raw31120step2Labels := by
      have ha : raw31120step2 = raw31120step1 := by apply Matrix.ext; unfold raw31120step2 raw31120step1; decide +kernel
      have hl : raw31120step1Labels = labelEmbedding1 ∘ raw31120step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31120step1 raw31120step1Labels raw31120step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3206 node3206Labels := by rfl

theorem canonical31121 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31121 raw31121Labels = mixedMoment B node3168 node3168Labels := by
  calc
    mixedMoment B raw31121 raw31121Labels = mixedMoment B raw31121step0 raw31121step0Labels := by
      have ha : raw31121step0 = (fun i j => raw31121 (permutation152 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31121step0 raw31121; decide +kernel
      have hl : raw31121step0Labels = raw31121Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31121 raw31121Labels permutation152 permutation7
    mixedMoment B raw31121step0 raw31121step0Labels = mixedMoment B raw31121step1 raw31121step1Labels := by
      have ha : raw31121step1 = raw31121step0 := by apply Matrix.ext; unfold raw31121step1 raw31121step0; decide +kernel
      have hl : raw31121step0Labels = labelEmbedding1 ∘ raw31121step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31121step0 raw31121step0Labels raw31121step1Labels labelEmbedding1 hl
    _ = mixedMoment B node3168 node3168Labels := by rfl

theorem canonical31122 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31122 raw31122Labels = mixedMoment B node3174 node3174Labels := by
  calc
    mixedMoment B raw31122 raw31122Labels = mixedMoment B raw31122step0 raw31122step0Labels := by
      have hz : ∀ j, raw31122 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31122step0 = (fun i j => raw31122 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31122step0 raw31122; decide +kernel
      have hl : raw31122step0Labels = raw31122Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31122 raw31122Labels permutation434 hz
    mixedMoment B raw31122step0 raw31122step0Labels = mixedMoment B raw31122step1 raw31122step1Labels := by
      have ha : raw31122step1 = (fun i j => raw31122step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31122step1 raw31122step0; decide +kernel
      have hl : raw31122step1Labels = raw31122step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31122step0 raw31122step0Labels permutation32 permutation7
    mixedMoment B raw31122step1 raw31122step1Labels = mixedMoment B raw31122step2 raw31122step2Labels := by
      have ha : raw31122step2 = raw31122step1 := by apply Matrix.ext; unfold raw31122step2 raw31122step1; decide +kernel
      have hl : raw31122step1Labels = labelEmbedding1 ∘ raw31122step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31122step1 raw31122step1Labels raw31122step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3174 node3174Labels := by rfl

theorem canonical31123 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31123 raw31123Labels = mixedMoment B node3159 node3159Labels := by
  calc
    mixedMoment B raw31123 raw31123Labels = mixedMoment B raw31123step0 raw31123step0Labels := by
      have hz : ∀ j, raw31123 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31123step0 = (fun i j => raw31123 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31123step0 raw31123; decide +kernel
      have hl : raw31123step0Labels = raw31123Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31123 raw31123Labels permutation434 hz
    mixedMoment B raw31123step0 raw31123step0Labels = mixedMoment B raw31123step1 raw31123step1Labels := by
      have ha : raw31123step1 = (fun i j => raw31123step0 (permutation52 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31123step1 raw31123step0; decide +kernel
      have hl : raw31123step1Labels = raw31123step0Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31123step0 raw31123step0Labels permutation52 permutation5
    mixedMoment B raw31123step1 raw31123step1Labels = mixedMoment B raw31123step2 raw31123step2Labels := by
      have ha : raw31123step2 = -raw31123step1 := by apply Matrix.ext; change ∀ i j, raw31123step2 i j = -(raw31123step1 i j); unfold raw31123step2 raw31123step1; decide +kernel
      have hl : raw31123step2Labels = raw31123step1Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31123step2 raw31123step2Labels = mixedMoment B raw31123step3 raw31123step3Labels := by
      have ha : raw31123step3 = raw31123step2 := by apply Matrix.ext; unfold raw31123step3 raw31123step2; decide +kernel
      have hl : raw31123step2Labels = labelEmbedding1 ∘ raw31123step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31123step2 raw31123step2Labels raw31123step3Labels labelEmbedding1 hl
    _ = mixedMoment B node3159 node3159Labels := by rfl

theorem canonical31124 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31124 raw31124Labels = mixedMoment B node1371 node1371Labels := by
  calc
    mixedMoment B raw31124 raw31124Labels = mixedMoment B raw31124step0 raw31124step0Labels := by
      have hz : ∀ j, raw31124 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31124step0 = (fun i j => raw31124 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31124step0 raw31124; decide +kernel
      have hl : raw31124step0Labels = raw31124Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31124 raw31124Labels permutation346 hz
    mixedMoment B raw31124step0 raw31124step0Labels = mixedMoment B raw31124step1 raw31124step1Labels := by
      have ha : raw31124step1 = (fun i j => raw31124step0 (permutation52 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31124step1 raw31124step0; decide +kernel
      have hl : raw31124step1Labels = raw31124step0Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31124step0 raw31124step0Labels permutation52 permutation5
    mixedMoment B raw31124step1 raw31124step1Labels = mixedMoment B raw31124step2 raw31124step2Labels := by
      have ha : raw31124step2 = -raw31124step1 := by apply Matrix.ext; change ∀ i j, raw31124step2 i j = -(raw31124step1 i j); unfold raw31124step2 raw31124step1; decide +kernel
      have hl : raw31124step2Labels = raw31124step1Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31124step2 raw31124step2Labels = mixedMoment B raw31124step3 raw31124step3Labels := by
      have ha : raw31124step3 = raw31124step2 := by apply Matrix.ext; unfold raw31124step3 raw31124step2; decide +kernel
      have hl : raw31124step2Labels = labelEmbedding1 ∘ raw31124step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31124step2 raw31124step2Labels raw31124step3Labels labelEmbedding1 hl
    _ = mixedMoment B node1371 node1371Labels := by rfl

theorem canonical31125 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31125 raw31125Labels = mixedMoment B node3206 node3206Labels := by
  calc
    mixedMoment B raw31125 raw31125Labels = mixedMoment B raw31125step0 raw31125step0Labels := by
      have hz : ∀ j, raw31125 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31125step0 = (fun i j => raw31125 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31125step0 raw31125; decide +kernel
      have hl : raw31125step0Labels = raw31125Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31125 raw31125Labels permutation346 hz
    mixedMoment B raw31125step0 raw31125step0Labels = mixedMoment B raw31125step1 raw31125step1Labels := by
      have ha : raw31125step1 = (fun i j => raw31125step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31125step1 raw31125step0; decide +kernel
      have hl : raw31125step1Labels = raw31125step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31125step0 raw31125step0Labels permutation32 permutation7
    mixedMoment B raw31125step1 raw31125step1Labels = mixedMoment B raw31125step2 raw31125step2Labels := by
      have ha : raw31125step2 = raw31125step1 := by apply Matrix.ext; unfold raw31125step2 raw31125step1; decide +kernel
      have hl : raw31125step1Labels = labelEmbedding1 ∘ raw31125step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31125step1 raw31125step1Labels raw31125step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3206 node3206Labels := by rfl

theorem canonical31126 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31126 raw31126Labels = mixedMoment B node3168 node3168Labels := by
  calc
    mixedMoment B raw31126 raw31126Labels = mixedMoment B raw31126step0 raw31126step0Labels := by
      have ha : raw31126step0 = (fun i j => raw31126 (permutation158 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31126step0 raw31126; decide +kernel
      have hl : raw31126step0Labels = raw31126Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31126 raw31126Labels permutation158 permutation7
    mixedMoment B raw31126step0 raw31126step0Labels = mixedMoment B raw31126step1 raw31126step1Labels := by
      have ha : raw31126step1 = raw31126step0 := by apply Matrix.ext; unfold raw31126step1 raw31126step0; decide +kernel
      have hl : raw31126step0Labels = labelEmbedding1 ∘ raw31126step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31126step0 raw31126step0Labels raw31126step1Labels labelEmbedding1 hl
    _ = mixedMoment B node3168 node3168Labels := by rfl

theorem canonical31127 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31127 raw31127Labels = mixedMoment B node3174 node3174Labels := by
  calc
    mixedMoment B raw31127 raw31127Labels = mixedMoment B raw31127step0 raw31127step0Labels := by
      have hz : ∀ j, raw31127 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31127step0 = (fun i j => raw31127 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31127step0 raw31127; decide +kernel
      have hl : raw31127step0Labels = raw31127Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31127 raw31127Labels permutation346 hz
    mixedMoment B raw31127step0 raw31127step0Labels = mixedMoment B raw31127step1 raw31127step1Labels := by
      have ha : raw31127step1 = (fun i j => raw31127step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31127step1 raw31127step0; decide +kernel
      have hl : raw31127step1Labels = raw31127step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31127step0 raw31127step0Labels permutation32 permutation7
    mixedMoment B raw31127step1 raw31127step1Labels = mixedMoment B raw31127step2 raw31127step2Labels := by
      have ha : raw31127step2 = raw31127step1 := by apply Matrix.ext; unfold raw31127step2 raw31127step1; decide +kernel
      have hl : raw31127step1Labels = labelEmbedding1 ∘ raw31127step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31127step1 raw31127step1Labels raw31127step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3174 node3174Labels := by rfl

theorem canonical31128 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31128 raw31128Labels = mixedMoment B node3159 node3159Labels := by
  calc
    mixedMoment B raw31128 raw31128Labels = mixedMoment B raw31128step0 raw31128step0Labels := by
      have hz : ∀ j, raw31128 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31128step0 = (fun i j => raw31128 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31128step0 raw31128; decide +kernel
      have hl : raw31128step0Labels = raw31128Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31128 raw31128Labels permutation346 hz
    mixedMoment B raw31128step0 raw31128step0Labels = mixedMoment B raw31128step1 raw31128step1Labels := by
      have ha : raw31128step1 = (fun i j => raw31128step0 (permutation52 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31128step1 raw31128step0; decide +kernel
      have hl : raw31128step1Labels = raw31128step0Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31128step0 raw31128step0Labels permutation52 permutation5
    mixedMoment B raw31128step1 raw31128step1Labels = mixedMoment B raw31128step2 raw31128step2Labels := by
      have ha : raw31128step2 = -raw31128step1 := by apply Matrix.ext; change ∀ i j, raw31128step2 i j = -(raw31128step1 i j); unfold raw31128step2 raw31128step1; decide +kernel
      have hl : raw31128step2Labels = raw31128step1Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31128step2 raw31128step2Labels = mixedMoment B raw31128step3 raw31128step3Labels := by
      have ha : raw31128step3 = raw31128step2 := by apply Matrix.ext; unfold raw31128step3 raw31128step2; decide +kernel
      have hl : raw31128step2Labels = labelEmbedding1 ∘ raw31128step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31128step2 raw31128step2Labels raw31128step3Labels labelEmbedding1 hl
    _ = mixedMoment B node3159 node3159Labels := by rfl

theorem canonical31129 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31129 raw31129Labels = mixedMoment B node1373 node1373Labels := by
  calc
    mixedMoment B raw31129 raw31129Labels = mixedMoment B raw31129step0 raw31129step0Labels := by
      have hz : ∀ j, raw31129 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31129step0 = (fun i j => raw31129 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31129step0 raw31129; decide +kernel
      have hl : raw31129step0Labels = raw31129Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31129 raw31129Labels permutation434 hz
    mixedMoment B raw31129step0 raw31129step0Labels = mixedMoment B raw31129step1 raw31129step1Labels := by
      have hz : ∀ j, raw31129step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31129step1 = (fun i j => raw31129step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31129step1 raw31129step0; decide +kernel
      have hl : raw31129step1Labels = raw31129step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31129step0 raw31129step0Labels permutation80 hz
    mixedMoment B raw31129step1 raw31129step1Labels = mixedMoment B raw31129step2 raw31129step2Labels := by
      have ha : raw31129step2 = (fun i j => raw31129step1 (permutation12 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31129step2 raw31129step1; decide +kernel
      have hl : raw31129step2Labels = raw31129step1Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31129step1 raw31129step1Labels permutation12 permutation5
    mixedMoment B raw31129step2 raw31129step2Labels = mixedMoment B raw31129step3 raw31129step3Labels := by
      have ha : raw31129step3 = -raw31129step2 := by apply Matrix.ext; change ∀ i j, raw31129step3 i j = -(raw31129step2 i j); unfold raw31129step3 raw31129step2; decide +kernel
      have hl : raw31129step3Labels = raw31129step2Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31129step3 raw31129step3Labels = mixedMoment B raw31129step4 raw31129step4Labels := by
      have ha : raw31129step4 = raw31129step3 := by apply Matrix.ext; unfold raw31129step4 raw31129step3; decide +kernel
      have hl : raw31129step3Labels = labelEmbedding1 ∘ raw31129step4Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31129step3 raw31129step3Labels raw31129step4Labels labelEmbedding1 hl
    _ = mixedMoment B node1373 node1373Labels := by rfl

theorem canonical31130 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31130 raw31130Labels = mixedMoment B node3095 node3095Labels := by
  calc
    mixedMoment B raw31130 raw31130Labels = mixedMoment B raw31130step0 raw31130step0Labels := by
      have hz : ∀ j, raw31130 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31130step0 = (fun i j => raw31130 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31130step0 raw31130; decide +kernel
      have hl : raw31130step0Labels = raw31130Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31130 raw31130Labels permutation434 hz
    mixedMoment B raw31130step0 raw31130step0Labels = mixedMoment B raw31130step1 raw31130step1Labels := by
      have hz : ∀ j, raw31130step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31130step1 = (fun i j => raw31130step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31130step1 raw31130step0; decide +kernel
      have hl : raw31130step1Labels = raw31130step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31130step0 raw31130step0Labels permutation80 hz
    mixedMoment B raw31130step1 raw31130step1Labels = mixedMoment B raw31130step2 raw31130step2Labels := by
      have ha : raw31130step2 = (fun i j => raw31130step1 (permutation23 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31130step2 raw31130step1; decide +kernel
      have hl : raw31130step2Labels = raw31130step1Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31130step1 raw31130step1Labels permutation23 permutation5
    mixedMoment B raw31130step2 raw31130step2Labels = mixedMoment B raw31130step3 raw31130step3Labels := by
      have ha : raw31130step3 = raw31130step2 := by apply Matrix.ext; unfold raw31130step3 raw31130step2; decide +kernel
      have hl : raw31130step2Labels = labelEmbedding1 ∘ raw31130step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31130step2 raw31130step2Labels raw31130step3Labels labelEmbedding1 hl
    _ = mixedMoment B node3095 node3095Labels := by rfl

theorem canonical31131 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31131 raw31131Labels = mixedMoment B node2872 node2872Labels := by
  calc
    mixedMoment B raw31131 raw31131Labels = mixedMoment B raw31131step0 raw31131step0Labels := by
      have hz : ∀ j, raw31131 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31131step0 = (fun i j => raw31131 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31131step0 raw31131; decide +kernel
      have hl : raw31131step0Labels = raw31131Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31131 raw31131Labels permutation434 hz
    mixedMoment B raw31131step0 raw31131step0Labels = mixedMoment B raw31131step1 raw31131step1Labels := by
      have ha : raw31131step1 = (fun i j => raw31131step0 (permutation115 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31131step1 raw31131step0; decide +kernel
      have hl : raw31131step1Labels = raw31131step0Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31131step0 raw31131step0Labels permutation115 permutation5
    mixedMoment B raw31131step1 raw31131step1Labels = mixedMoment B raw31131step2 raw31131step2Labels := by
      have ha : raw31131step2 = raw31131step1 := by apply Matrix.ext; unfold raw31131step2 raw31131step1; decide +kernel
      have hl : raw31131step1Labels = labelEmbedding1 ∘ raw31131step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31131step1 raw31131step1Labels raw31131step2Labels labelEmbedding1 hl
    _ = mixedMoment B node2872 node2872Labels := by rfl

theorem canonical31132 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31132 raw31132Labels = mixedMoment B node2872 node2872Labels := by
  calc
    mixedMoment B raw31132 raw31132Labels = mixedMoment B raw31132step0 raw31132step0Labels := by
      have hz : ∀ j, raw31132 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31132step0 = (fun i j => raw31132 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31132step0 raw31132; decide +kernel
      have hl : raw31132step0Labels = raw31132Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31132 raw31132Labels permutation346 hz
    mixedMoment B raw31132step0 raw31132step0Labels = mixedMoment B raw31132step1 raw31132step1Labels := by
      have ha : raw31132step1 = (fun i j => raw31132step0 (permutation115 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31132step1 raw31132step0; decide +kernel
      have hl : raw31132step1Labels = raw31132step0Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31132step0 raw31132step0Labels permutation115 permutation5
    mixedMoment B raw31132step1 raw31132step1Labels = mixedMoment B raw31132step2 raw31132step2Labels := by
      have ha : raw31132step2 = raw31132step1 := by apply Matrix.ext; unfold raw31132step2 raw31132step1; decide +kernel
      have hl : raw31132step1Labels = labelEmbedding1 ∘ raw31132step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31132step1 raw31132step1Labels raw31132step2Labels labelEmbedding1 hl
    _ = mixedMoment B node2872 node2872Labels := by rfl

theorem canonical31133 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31133 raw31133Labels = mixedMoment B node2887 node2887Labels := by
  calc
    mixedMoment B raw31133 raw31133Labels = mixedMoment B raw31133step0 raw31133step0Labels := by
      have hz : ∀ j, raw31133 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31133step0 = (fun i j => raw31133 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31133step0 raw31133; decide +kernel
      have hl : raw31133step0Labels = raw31133Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31133 raw31133Labels permutation434 hz
    mixedMoment B raw31133step0 raw31133step0Labels = mixedMoment B raw31133step1 raw31133step1Labels := by
      have hz : ∀ j, raw31133step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31133step1 = (fun i j => raw31133step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31133step1 raw31133step0; decide +kernel
      have hl : raw31133step1Labels = raw31133step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31133step0 raw31133step0Labels permutation80 hz
    mixedMoment B raw31133step1 raw31133step1Labels = mixedMoment B raw31133step2 raw31133step2Labels := by
      have ha : raw31133step2 = (fun i j => raw31133step1 (permutation23 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31133step2 raw31133step1; decide +kernel
      have hl : raw31133step2Labels = raw31133step1Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31133step1 raw31133step1Labels permutation23 permutation5
    mixedMoment B raw31133step2 raw31133step2Labels = mixedMoment B raw31133step3 raw31133step3Labels := by
      have ha : raw31133step3 = raw31133step2 := by apply Matrix.ext; unfold raw31133step3 raw31133step2; decide +kernel
      have hl : raw31133step2Labels = labelEmbedding1 ∘ raw31133step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31133step2 raw31133step2Labels raw31133step3Labels labelEmbedding1 hl
    _ = mixedMoment B node2887 node2887Labels := by rfl

theorem canonical31134 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31134 raw31134Labels = mixedMoment B node1444 node1444Labels := by
  calc
    mixedMoment B raw31134 raw31134Labels = mixedMoment B raw31134step0 raw31134step0Labels := by
      have hz : ∀ j, raw31134 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31134step0 = (fun i j => raw31134 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31134step0 raw31134; decide +kernel
      have hl : raw31134step0Labels = raw31134Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31134 raw31134Labels permutation434 hz
    mixedMoment B raw31134step0 raw31134step0Labels = mixedMoment B raw31134step1 raw31134step1Labels := by
      have hz : ∀ j, raw31134step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31134step1 = (fun i j => raw31134step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31134step1 raw31134step0; decide +kernel
      have hl : raw31134step1Labels = raw31134step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31134step0 raw31134step0Labels permutation80 hz
    mixedMoment B raw31134step1 raw31134step1Labels = mixedMoment B raw31134step2 raw31134step2Labels := by
      have ha : raw31134step2 = (fun i j => raw31134step1 (permutation12 i) (permutation5 j)) := by apply Matrix.ext; unfold raw31134step2 raw31134step1; decide +kernel
      have hl : raw31134step2Labels = raw31134step1Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31134step1 raw31134step1Labels permutation12 permutation5
    mixedMoment B raw31134step2 raw31134step2Labels = mixedMoment B raw31134step3 raw31134step3Labels := by
      have ha : raw31134step3 = -raw31134step2 := by apply Matrix.ext; change ∀ i j, raw31134step3 i j = -(raw31134step2 i j); unfold raw31134step3 raw31134step2; decide +kernel
      have hl : raw31134step3Labels = raw31134step2Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    mixedMoment B raw31134step3 raw31134step3Labels = mixedMoment B raw31134step4 raw31134step4Labels := by
      have ha : raw31134step4 = raw31134step3 := by apply Matrix.ext; unfold raw31134step4 raw31134step3; decide +kernel
      have hl : raw31134step3Labels = labelEmbedding1 ∘ raw31134step4Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31134step3 raw31134step3Labels raw31134step4Labels labelEmbedding1 hl
    _ = mixedMoment B node1444 node1444Labels := by rfl

theorem canonical31135 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31135 raw31135Labels = mixedMoment B node3216 node3216Labels := by
  calc
    mixedMoment B raw31135 raw31135Labels = mixedMoment B raw31135step0 raw31135step0Labels := by
      have hz : ∀ j, raw31135 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31135step0 = (fun i j => raw31135 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31135step0 raw31135; decide +kernel
      have hl : raw31135step0Labels = raw31135Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31135 raw31135Labels permutation434 hz
    mixedMoment B raw31135step0 raw31135step0Labels = mixedMoment B raw31135step1 raw31135step1Labels := by
      have hz : ∀ j, raw31135step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31135step1 = (fun i j => raw31135step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31135step1 raw31135step0; decide +kernel
      have hl : raw31135step1Labels = raw31135step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31135step0 raw31135step0Labels permutation80 hz
    mixedMoment B raw31135step1 raw31135step1Labels = mixedMoment B raw31135step2 raw31135step2Labels := by
      have ha : raw31135step2 = (fun i j => raw31135step1 (permutation8 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31135step2 raw31135step1; decide +kernel
      have hl : raw31135step2Labels = raw31135step1Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31135step1 raw31135step1Labels permutation8 permutation7
    mixedMoment B raw31135step2 raw31135step2Labels = mixedMoment B raw31135step3 raw31135step3Labels := by
      have ha : raw31135step3 = raw31135step2 := by apply Matrix.ext; unfold raw31135step3 raw31135step2; decide +kernel
      have hl : raw31135step2Labels = labelEmbedding1 ∘ raw31135step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31135step2 raw31135step2Labels raw31135step3Labels labelEmbedding1 hl
    _ = mixedMoment B node3216 node3216Labels := by rfl

theorem canonical31136 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31136 raw31136Labels = mixedMoment B node3178 node3178Labels := by
  calc
    mixedMoment B raw31136 raw31136Labels = mixedMoment B raw31136step0 raw31136step0Labels := by
      have hz : ∀ j, raw31136 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31136step0 = (fun i j => raw31136 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31136step0 raw31136; decide +kernel
      have hl : raw31136step0Labels = raw31136Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31136 raw31136Labels permutation434 hz
    mixedMoment B raw31136step0 raw31136step0Labels = mixedMoment B raw31136step1 raw31136step1Labels := by
      have ha : raw31136step1 = (fun i j => raw31136step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31136step1 raw31136step0; decide +kernel
      have hl : raw31136step1Labels = raw31136step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31136step0 raw31136step0Labels permutation32 permutation7
    mixedMoment B raw31136step1 raw31136step1Labels = mixedMoment B raw31136step2 raw31136step2Labels := by
      have ha : raw31136step2 = raw31136step1 := by apply Matrix.ext; unfold raw31136step2 raw31136step1; decide +kernel
      have hl : raw31136step1Labels = labelEmbedding1 ∘ raw31136step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31136step1 raw31136step1Labels raw31136step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3178 node3178Labels := by rfl

theorem canonical31137 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31137 raw31137Labels = mixedMoment B node3178 node3178Labels := by
  calc
    mixedMoment B raw31137 raw31137Labels = mixedMoment B raw31137step0 raw31137step0Labels := by
      have hz : ∀ j, raw31137 (permutation346 0) j = 0 := by decide +kernel
      have ha : raw31137step0 = (fun i j => raw31137 (permutation346 i.succ) j) := by apply Matrix.ext; unfold raw31137step0 raw31137; decide +kernel
      have hl : raw31137step0Labels = raw31137Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31137 raw31137Labels permutation346 hz
    mixedMoment B raw31137step0 raw31137step0Labels = mixedMoment B raw31137step1 raw31137step1Labels := by
      have ha : raw31137step1 = (fun i j => raw31137step0 (permutation32 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31137step1 raw31137step0; decide +kernel
      have hl : raw31137step1Labels = raw31137step0Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31137step0 raw31137step0Labels permutation32 permutation7
    mixedMoment B raw31137step1 raw31137step1Labels = mixedMoment B raw31137step2 raw31137step2Labels := by
      have ha : raw31137step2 = raw31137step1 := by apply Matrix.ext; unfold raw31137step2 raw31137step1; decide +kernel
      have hl : raw31137step1Labels = labelEmbedding1 ∘ raw31137step2Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31137step1 raw31137step1Labels raw31137step2Labels labelEmbedding1 hl
    _ = mixedMoment B node3178 node3178Labels := by rfl

theorem canonical31138 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw31138 raw31138Labels = mixedMoment B node3188 node3188Labels := by
  calc
    mixedMoment B raw31138 raw31138Labels = mixedMoment B raw31138step0 raw31138step0Labels := by
      have hz : ∀ j, raw31138 (permutation434 0) j = 0 := by decide +kernel
      have ha : raw31138step0 = (fun i j => raw31138 (permutation434 i.succ) j) := by apply Matrix.ext; unfold raw31138step0 raw31138; decide +kernel
      have hl : raw31138step0Labels = raw31138Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31138 raw31138Labels permutation434 hz
    mixedMoment B raw31138step0 raw31138step0Labels = mixedMoment B raw31138step1 raw31138step1Labels := by
      have hz : ∀ j, raw31138step0 (permutation80 0) j = 0 := by decide +kernel
      have ha : raw31138step1 = (fun i j => raw31138step0 (permutation80 i.succ) j) := by apply Matrix.ext; unfold raw31138step1 raw31138step0; decide +kernel
      have hl : raw31138step1Labels = raw31138step0Labels := by decide +kernel
      rw [ha, hl]
      exact delete_zero_row (by decide) B raw31138step0 raw31138step0Labels permutation80 hz
    mixedMoment B raw31138step1 raw31138step1Labels = mixedMoment B raw31138step2 raw31138step2Labels := by
      have ha : raw31138step2 = (fun i j => raw31138step1 (permutation8 i) (permutation7 j)) := by apply Matrix.ext; unfold raw31138step2 raw31138step1; decide +kernel
      have hl : raw31138step2Labels = raw31138step1Labels ∘ permutation7 := by decide +kernel
      rw [ha, hl]
      exact permute B raw31138step1 raw31138step1Labels permutation8 permutation7
    mixedMoment B raw31138step2 raw31138step2Labels = mixedMoment B raw31138step3 raw31138step3Labels := by
      have ha : raw31138step3 = raw31138step2 := by apply Matrix.ext; unfold raw31138step3 raw31138step2; decide +kernel
      have hl : raw31138step2Labels = labelEmbedding1 ∘ raw31138step3Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw31138step2 raw31138step2Labels raw31138step3Labels labelEmbedding1 hl
    _ = mixedMoment B node3188 node3188Labels := by rfl

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Canonical3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem canonical424 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw424 raw424Labels = mixedMoment B node3178 node3178Labels := by
  calc
    mixedMoment B raw424 raw424Labels = mixedMoment B raw424step0 raw424step0Labels := by
      have ha : raw424step0 = (fun i j => raw424 (permutation32 i) (permutation5 j)) := by apply Matrix.ext; unfold raw424step0 raw424; decide +kernel
      have hl : raw424step0Labels = raw424Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw424 raw424Labels permutation32 permutation5
    mixedMoment B raw424step0 raw424step0Labels = mixedMoment B raw424step1 raw424step1Labels := by
      have ha : raw424step1 = raw424step0 := by apply Matrix.ext; unfold raw424step1 raw424step0; decide +kernel
      have hl : raw424step0Labels = labelEmbedding1 ∘ raw424step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw424step0 raw424step0Labels raw424step1Labels labelEmbedding1 hl
    _ = mixedMoment B node3178 node3178Labels := by rfl

theorem canonical425 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw425 raw425Labels = mixedMoment B node231 node231Labels := by
  calc
    mixedMoment B raw425 raw425Labels = mixedMoment B raw425step0 raw425step0Labels := by
      have ha : raw425step0 = (fun i j => raw425 (permutation39 i) (permutation6 j)) := by apply Matrix.ext; unfold raw425step0 raw425; decide +kernel
      have hl : raw425step0Labels = raw425Labels ∘ permutation6 := by decide +kernel
      rw [ha, hl]
      exact permute B raw425 raw425Labels permutation39 permutation6
    mixedMoment B raw425step0 raw425step0Labels = mixedMoment B raw425step1 raw425step1Labels := by
      have ha : raw425step1 = -raw425step0 := by apply Matrix.ext; change ∀ i j, raw425step1 i j = -(raw425step0 i j); unfold raw425step1 raw425step0; decide +kernel
      have hl : raw425step1Labels = raw425step0Labels := by decide +kernel
      rw [ha, hl]
      exact (mixedMoment_neg B _hB _ _).symm
    _ = mixedMoment B node231 node231Labels := by rfl

theorem canonical438 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw438 raw438Labels = mixedMoment B node3188 node3188Labels := by
  calc
    mixedMoment B raw438 raw438Labels = mixedMoment B raw438step0 raw438step0Labels := by
      have ha : raw438step0 = (fun i j => raw438 (permutation8 i) (permutation5 j)) := by apply Matrix.ext; unfold raw438step0 raw438; decide +kernel
      have hl : raw438step0Labels = raw438Labels ∘ permutation5 := by decide +kernel
      rw [ha, hl]
      exact permute B raw438 raw438Labels permutation8 permutation5
    mixedMoment B raw438step0 raw438step0Labels = mixedMoment B raw438step1 raw438step1Labels := by
      have ha : raw438step1 = raw438step0 := by apply Matrix.ext; unfold raw438step1 raw438step0; decide +kernel
      have hl : raw438step0Labels = labelEmbedding1 ∘ raw438step1Labels := by decide +kernel
      rw [ha]
      exact rename_labels (by decide) B raw438step0 raw438step0Labels raw438step1Labels labelEmbedding1 hl
    _ = mixedMoment B node3188 node3188Labels := by rfl

theorem canonical439 (B : Fin 7 → Basis) (_hB : IsMUBFamily B) :
    mixedMoment B raw439 raw439Labels = mixedMoment B node252 node252Labels := by
  calc
    mixedMoment B raw439 raw439Labels = mixedMoment B raw439step0 raw439step0Labels := by
      have ha : raw439step0 = (fun i j => raw439 (permutation8 i) (permutation4 j)) := by apply Matrix.ext; unfold raw439step0 raw439; decide +kernel
      have hl : raw439step0Labels = raw439Labels ∘ permutation4 := by decide +kernel
      rw [ha, hl]
      exact permute B raw439 raw439Labels permutation8 permutation4
    _ = mixedMoment B node252 node252Labels := by rfl

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_FiniteSums
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem sum_fin_five {R : Type*} [AddCommMonoid R] (f : Fin 5 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _
  ac_rfl

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_GroupedColumns
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Explicit grouping formulas for the two- and three-column equality
patterns. These discharge the dependent finite-label calculations once,
so concrete certificate rows need only ordinary integer arithmetic. -/

open scoped BigOperators
namespace MUB6

theorem groupedColumns_family3_0 {p : ℕ} (A : Matrix (Fin p) (Fin 3) ℤ) :
    groupedColumns A (EqualityPatterns.family3.label 0) =
      (fun i (_ : Fin 1) => A i 0 + A i 1 + A i 2) := by
  change groupedColumns A (fun _ : Fin 3 => (0 : Fin 1)) = _
  ext i b
  have hb : b = 0 := Subsingleton.elim _ _
  subst b
  simp [groupedColumns, Fin.sum_univ_succ, add_assoc]

theorem groupedColumns_family3_1 {p : ℕ} (A : Matrix (Fin p) (Fin 3) ℤ) :
    groupedColumns A (EqualityPatterns.family3.label 1) =
      (fun i => ![A i 0 + A i 1, A i 2]) := by
  change groupedColumns A (![0, 0, 1] : Fin 3 → Fin 2) = _
  ext i b
  fin_cases b <;> simp [groupedColumns, Finset.sum_filter, Fin.sum_univ_succ]

theorem groupedColumns_family3_2 {p : ℕ} (A : Matrix (Fin p) (Fin 3) ℤ) :
    groupedColumns A (EqualityPatterns.family3.label 2) =
      (fun i => ![A i 0 + A i 2, A i 1]) := by
  change groupedColumns A (![0, 1, 0] : Fin 3 → Fin 2) = _
  ext i b
  fin_cases b <;> simp [groupedColumns, Finset.sum_filter, Fin.sum_univ_succ]

theorem groupedColumns_family3_3 {p : ℕ} (A : Matrix (Fin p) (Fin 3) ℤ) :
    groupedColumns A (EqualityPatterns.family3.label 3) =
      (fun i => ![A i 0, A i 1 + A i 2]) := by
  change groupedColumns A (![0, 1, 1] : Fin 3 → Fin 2) = _
  ext i b
  fin_cases b <;> simp [groupedColumns, Finset.sum_filter, Fin.sum_univ_succ]

theorem groupedColumns_family3_4 {p : ℕ} (A : Matrix (Fin p) (Fin 3) ℤ) :
    groupedColumns A (EqualityPatterns.family3.label 4) = A := by
  change groupedColumns A (fun j : Fin 3 => j) = _
  ext i b
  simp [groupedColumns, Finset.sum_filter]

end MUB6

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_PairAverage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6.Certificate.MixedSemantics

theorem eval_familyPairVector (B : Fin 7 → Basis) (v : Sparse (Fin 909)) :
    Sparse.eval v (familyPairVector B) =
      familyAverage B (fun H => Sparse.eval v (PairSemantics.momentVector H)) := by
  unfold familyPairVector familyAverage
  rw [Sparse.eval_average]
  apply average_congr
  intro r
  exact Sparse.eval_average v _

theorem familyPairMoment_of_pointwise {p n : ℕ} (B : Fin 7 → Basis)
    (hB : IsMUBFamily B) (A : Matrix (Fin p) (Fin n) ℤ) (v : Sparse (Fin 909))
    (h : ∀ H, IsHadamard H →
      injectiveMoment H A = Sparse.eval v (PairSemantics.momentVector H)) :
    familyPairMoment B A = Sparse.eval v (familyPairVector B) := by
  rw [eval_familyPairVector]
  unfold familyPairMoment familyAverage
  apply average_congr
  intro r
  apply average_congr
  intro s
  exact h _ (relativeMatrix_isHadamard B hB r s)

end MUB6.Certificate.MixedSemantics

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_NumericVector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace MUB6.Certificate.MixedSemantics

theorem integer_eval_numericVector (B : Fin 7 → Basis) (v : Integer.Sparse (Fin 3237)) :
    Integer.Sparse.eval v (numericVector B) =
      Integer.Sparse.eval (Integer.Sparse.reindex keyMap v) (mixedVector B) := by
  rw [Integer.Sparse.eval_reindex]
  rfl

end MUB6.Certificate.MixedSemantics

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SingleRules
attribute [-simp] _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

/-- The five equality patterns for three sampled column indices. -/
theorem single_label_three {p : ℕ} (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (A : Matrix (Fin p) (Fin 3) ℤ) :
    mixedMoment B A (fun _ => (0 : Fin 1)) =
      (1 / 36 : ℝ) * familyPairMoment B (groupedColumns A (EqualityPatterns.family3.label 0)) +
      (5 / 36 : ℝ) * familyPairMoment B (groupedColumns A (EqualityPatterns.family3.label 1)) +
      (5 / 36 : ℝ) * familyPairMoment B (groupedColumns A (EqualityPatterns.family3.label 2)) +
      (5 / 36 : ℝ) * familyPairMoment B (groupedColumns A (EqualityPatterns.family3.label 3)) +
      (5 / 9 : ℝ) * familyPairMoment B (groupedColumns A (EqualityPatterns.family3.label 4)) := by
  have h := mixedMoment_single_label_partition B hB A
    EqualityPatterns.family3 EqualityPatterns.covers3
  rw [sum_fin_five] at h
  norm_num [Fintype.card_embedding_eq, Coord, EqualityPatterns.family3,
    EqualityPatterns.blocks3, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Nat.descFactorial] at h
  exact h

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical436 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw436 = injectiveMoment H node698 := by
  calc
    injectiveMoment H raw436 = injectiveMoment H raw436step0 := by
      have heq : raw436step0 = (fun i j => raw436 (permutation84 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw436 permutation84 permutation5
    _ = injectiveMoment H node698 := by rfl

theorem canonical442 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw442 = injectiveMoment H node214 := by
  calc
    injectiveMoment H raw442 = injectiveMoment H raw442step0 := by
      have heq : raw442step0 = (fun i j => raw442 (permutation22 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw442 permutation22 permutation6
    _ = injectiveMoment H node214 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical249
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7977 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7977 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw7977 = injectiveMoment H raw7977step0 := by
      have heq : raw7977step0 = raw7977.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw7977).symm
    injectiveMoment H raw7977step0 = injectiveMoment H raw7977step1 := by
      have heq : raw7977step1 = (fun i j => raw7977step0 (permutation5 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7977step0 permutation5 permutation2
    _ = injectiveMoment H node10 := by rfl

theorem canonical7980 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7980 = injectiveMoment H node0 := by
  calc
    injectiveMoment H raw7980 = injectiveMoment H raw7980step0 := by
      have hz : ∀ j, raw7980 (permutation27 0) j = 0 := by decide +kernel
      have heq : raw7980step0 = (fun i j => raw7980 (permutation27 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7980 permutation27 hz
    injectiveMoment H raw7980step0 = injectiveMoment H raw7980step1 := by
      have hz : ∀ j, raw7980step0 (permutation7 0) j = 0 := by decide +kernel
      have heq : raw7980step1 = (fun i j => raw7980step0 (permutation7 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7980step0 permutation7 hz
    injectiveMoment H raw7980step1 = injectiveMoment H raw7980step2 := by
      have hz : ∀ j, raw7980step1 (permutation2 0) j = 0 := by decide +kernel
      have heq : raw7980step2 = (fun i j => raw7980step1 (permutation2 i.succ) j) := by ext i j; fin_cases i; fin_cases j; decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7980step1 permutation2 hz
    injectiveMoment H raw7980step2 = injectiveMoment H raw7980step3 := by
      have hz : ∀ j, raw7980step2 (permutation0 0) j = 0 := by decide +kernel
      have heq : raw7980step3 = (fun i j => raw7980step2 (permutation0 i.succ) j) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7980step2 permutation0 hz
    injectiveMoment H raw7980step3 = injectiveMoment H raw7980step4 := by
      have hz : ∀ i, raw7980step3 i (permutation0 0) = 0 := by decide +kernel
      have heq : raw7980step4 = (fun i j => raw7980step3 i (permutation0 j.succ)) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw7980step3 permutation0 hz
    _ = injectiveMoment H node0 := by rfl

theorem canonical7981 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7981 = injectiveMoment H node0 := by
  calc
    injectiveMoment H raw7981 = injectiveMoment H raw7981step0 := by
      have hz : ∀ j, raw7981 (permutation128 0) j = 0 := by decide +kernel
      have heq : raw7981step0 = (fun i j => raw7981 (permutation128 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7981 permutation128 hz
    injectiveMoment H raw7981step0 = injectiveMoment H raw7981step1 := by
      have hz : ∀ j, raw7981step0 (permutation27 0) j = 0 := by decide +kernel
      have heq : raw7981step1 = (fun i j => raw7981step0 (permutation27 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7981step0 permutation27 hz
    injectiveMoment H raw7981step1 = injectiveMoment H raw7981step2 := by
      have hz : ∀ j, raw7981step1 (permutation7 0) j = 0 := by decide +kernel
      have heq : raw7981step2 = (fun i j => raw7981step1 (permutation7 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7981step1 permutation7 hz
    injectiveMoment H raw7981step2 = injectiveMoment H raw7981step3 := by
      have hz : ∀ j, raw7981step2 (permutation2 0) j = 0 := by decide +kernel
      have heq : raw7981step3 = (fun i j => raw7981step2 (permutation2 i.succ) j) := by ext i j; fin_cases i; fin_cases j; decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7981step2 permutation2 hz
    injectiveMoment H raw7981step3 = injectiveMoment H raw7981step4 := by
      have hz : ∀ j, raw7981step3 (permutation0 0) j = 0 := by decide +kernel
      have heq : raw7981step4 = (fun i j => raw7981step3 (permutation0 i.succ) j) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7981step3 permutation0 hz
    injectiveMoment H raw7981step4 = injectiveMoment H raw7981step5 := by
      have hz : ∀ i, raw7981step4 i (permutation0 0) = 0 := by decide +kernel
      have heq : raw7981step5 = (fun i j => raw7981step4 i (permutation0 j.succ)) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw7981step4 permutation0 hz
    _ = injectiveMoment H node0 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical26
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical841 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw841 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw841 = injectiveMoment H raw841step0 := by
      have heq : raw841step0 = raw841.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw841).symm
    injectiveMoment H raw841step0 = injectiveMoment H raw841step1 := by
      have heq : raw841step1 = (fun i j => raw841step0 (permutation4 i) (permutation1 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw841step0 permutation4 permutation1
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical27
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical867 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw867 = injectiveMoment H node118 := by
  rfl

theorem canonical872 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw872 = injectiveMoment H node25 := by
  rfl

theorem canonical877 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw877 = injectiveMoment H node25 := by
  calc
    injectiveMoment H raw877 = injectiveMoment H raw877step0 := by
      have hz : ∀ j, raw877 (permutation57 0) j = 0 := by decide +kernel
      have heq : raw877step0 = (fun i j => raw877 (permutation57 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw877 permutation57 hz
    _ = injectiveMoment H node25 := by rfl

theorem canonical887 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw887 = injectiveMoment H node3 := by
  calc
    injectiveMoment H raw887 = injectiveMoment H raw887step0 := by
      have hz : ∀ j, raw887 (permutation21 0) j = 0 := by decide +kernel
      have heq : raw887step0 = (fun i j => raw887 (permutation21 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw887 permutation21 hz
    injectiveMoment H raw887step0 = injectiveMoment H raw887step1 := by
      have hz : ∀ j, raw887step0 (permutation5 0) j = 0 := by decide +kernel
      have heq : raw887step1 = (fun i j => raw887step0 (permutation5 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw887step0 permutation5 hz
    _ = injectiveMoment H node3 := by rfl

theorem canonical895 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw895 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw895 = injectiveMoment H raw895step0 := by
      have hz : ∀ j, raw895 (permutation15 0) j = 0 := by decide +kernel
      have heq : raw895step0 = (fun i j => raw895 (permutation15 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw895 permutation15 hz
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical28
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical909 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw909 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw909 = injectiveMoment H raw909step0 := by
      have hz : ∀ j, raw909 (permutation21 0) j = 0 := by decide +kernel
      have heq : raw909step0 = (fun i j => raw909 (permutation21 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw909 permutation21 hz
    _ = injectiveMoment H node10 := by rfl

theorem canonical914 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw914 = injectiveMoment H node26 := by
  rfl

theorem canonical917 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw917 = injectiveMoment H node10 := by
  rfl

theorem canonical924 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw924 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw924 = injectiveMoment H raw924step0 := by
      have heq : raw924step0 = (fun i j => raw924 (permutation4 i) (permutation1 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw924 permutation4 permutation1
    _ = injectiveMoment H node10 := by rfl

theorem canonical926 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw926 = injectiveMoment H node3 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical282
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical9032 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw9032 = injectiveMoment H node11 := by
  calc
    injectiveMoment H raw9032 = injectiveMoment H raw9032step0 := by
      have hz : ∀ j, raw9032 (permutation9 0) j = 0 := by decide +kernel
      have heq : raw9032step0 = (fun i j => raw9032 (permutation9 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw9032 permutation9 hz
    injectiveMoment H raw9032step0 = injectiveMoment H raw9032step1 := by
      have heq : raw9032step1 = (fun i j => raw9032step0 (permutation5 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw9032step0 permutation5 permutation2
    _ = injectiveMoment H node11 := by rfl

theorem canonical9033 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw9033 = injectiveMoment H node11 := by
  calc
    injectiveMoment H raw9033 = injectiveMoment H raw9033step0 := by
      have hz : ∀ j, raw9033 (permutation128 0) j = 0 := by decide +kernel
      have heq : raw9033step0 = (fun i j => raw9033 (permutation128 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw9033 permutation128 hz
    injectiveMoment H raw9033step0 = injectiveMoment H raw9033step1 := by
      have hz : ∀ j, raw9033step0 (permutation9 0) j = 0 := by decide +kernel
      have heq : raw9033step1 = (fun i j => raw9033step0 (permutation9 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw9033step0 permutation9 hz
    injectiveMoment H raw9033step1 = injectiveMoment H raw9033step2 := by
      have heq : raw9033step2 = (fun i j => raw9033step1 (permutation5 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw9033step1 permutation5 permutation2
    _ = injectiveMoment H node11 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_Moments_MomentContraction
attribute [-simp] _root_.OAI.MUB6.embedCharge_apply _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero _root_.OAI.MUB6.offDiagSum_zero _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Orthogonality relations for injective moments. The saturated relation uses
only six-row moments, even though its generating exponent array has seven rows. -/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace MUB6

theorem rowMonomial_difference {q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (v w : Fin q) (t : Coord) (κ : Fin q ↪ Coord) :
    rowMonomial H (Pi.single v 1 - Pi.single w 1) t κ =
      H t (κ v) * conj (H t (κ w)) := by
  classical
  simp only [rowMonomial, Pi.sub_apply, zpow_sub₀ (unit_ne_zero (hH.1 _ _)),
    Finset.prod_div_distrib]
  have hv : (∏ j, H t (κ j) ^ ((Pi.single v 1 : Fin q → ℤ) j)) = H t (κ v) := by
    simp [Pi.single_apply]
  have hw : (∏ j, H t (κ j) ^ ((Pi.single w 1 : Fin q → ℤ) j)) = H t (κ w) := by
    simp [Pi.single_apply]
  rw [hv, hw, div_eq_mul_inv, unit_inv_eq_conj (hH.1 _ _)]

theorem rowMonomial_sum_zero {q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (v w : Fin q) (hvw : v ≠ w) (κ : Fin q ↪ Coord) :
    (∑ t, rowMonomial H (Pi.single v 1 - Pi.single w 1) t κ) = 0 := by
  simp_rw [rowMonomial_difference hH]
  have hkwv : κ w ≠ κ v := fun h => hvw (κ.injective h.symm)
  simpa only [hkwv, ite_false, if_false, mul_comm] using hH.column_orthogonal (κ w) (κ v)

theorem contractionMonomial_sum_zero {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1)
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    (∑ t, contractionMonomial H A ρ κ t) = 0 := by
  simp only [contractionMonomial, hA, ← Finset.mul_sum, rowMonomial_sum_zero hH v w hvw,
    mul_zero]

theorem contractionMonomial_new {p q : ℕ} (H : CMatrix)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ)
    (ρ : Fin (p + 1) ↪ Coord) (κ : Fin q ↪ Coord) :
    contractionMonomial H A (Sampling.dropFirst ρ) κ (ρ 0) =
      exponentMonomial H A ρ κ := by
  simp only [contractionMonomial, exponentMonomial, rowMonomial, Fin.prod_univ_succ,
    Sampling.dropFirst_apply]
  exact mul_comm _ _

theorem contractionMonomial_occupied {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ)
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) (j : Fin p) :
    contractionMonomial H A ρ κ (ρ j) = exponentMonomial H (mergeFirst A j) ρ κ := by
  classical
  simp only [contractionMonomial, exponentMonomial, mergeFirst,
    zpow_add₀ (unit_ne_zero (hH.1 _ _)), Finset.prod_mul_distrib]
  congr 1
  simp [rowMonomial]

theorem contractionIntegrand_sum_zero {p q : ℕ} {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1)
    (ρ : Fin p ↪ Coord) (κ : Fin q ↪ Coord) :
    (∑ t, contractionIntegrand H A ρ κ t) = 0 := by
  simp only [contractionIntegrand, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Complex.re_sum, contractionMonomial_sum_zero hH A v w hvw hA,
    contractionMonomial_sum_zero hH.transpose A v w hvw hA, Complex.zero_re,
    zero_add, zero_mul]

/-- The coefficient is 6-p, where p is the number of rows other than the
contracted row. Equivalently it is 7 minus the original row count. -/
theorem injectiveMoment_first_row_contraction {p q : ℕ} (hp : p < 6)
    {H : CMatrix} (hH : IsHadamard H)
    (A : Matrix (Fin (p + 1)) (Fin q) ℤ) (v w : Fin q) (hvw : v ≠ w)
    (hA : A 0 = Pi.single v 1 - Pi.single w 1) :
    ((6 - p : ℕ) : ℝ) * injectiveMoment H A +
      (∑ j, injectiveMoment H (mergeFirst A j)) = 0 := by
  have ht (κ : Fin q ↪ Coord) := Sampling.average_contraction hp
    (fun ρ t => contractionIntegrand H A ρ κ t)
    (fun ρ => contractionIntegrand_sum_zero hH A v w hvw hA ρ κ)
  have hav : average (fun κ : Fin q ↪ Coord =>
      ((6 - p : ℕ) : ℝ) *
        average (fun ρ : Fin (p + 1) ↪ Coord =>
          contractionIntegrand H A (Sampling.dropFirst ρ) κ (ρ 0)) +
        ∑ j : Fin p, average (fun ρ : Fin p ↪ Coord =>
          contractionIntegrand H A ρ κ (ρ j))) = 0 := by
    simp only [ht, average_zero]
  rw [average_add, average_mul, average_sum] at hav
  simp only [contractionIntegrand, contractionMonomial_new,
    contractionMonomial_occupied hH, contractionMonomial_occupied hH.transpose] at hav
  simp only [injectiveMoment_reverse_iterated] at hav
  exact hav

end MUB6

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical161
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5169 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5169 = injectiveMoment H node4 := by
  clear _hH
  calc
    injectiveMoment H raw5169 = injectiveMoment H raw5169step0 := by
      have hz : ∀ j, raw5169 (permutation21 0) j = 0 := by decide +kernel
      have heq : raw5169step0 = (fun i j => raw5169 (permutation21 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw5169 permutation21 hz
    injectiveMoment H raw5169step0 = injectiveMoment H raw5169step1 := by
      have hz : ∀ j, raw5169step0 (permutation5 0) j = 0 := by decide +kernel
      have heq : raw5169step1 = (fun i j => raw5169step0 (permutation5 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw5169step0 permutation5 hz
    _ = injectiveMoment H node4 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical162
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5199 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5199 = injectiveMoment H node11 := by
  rfl

theorem canonical5210 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5210 = injectiveMoment H node4 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical170
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5458 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5458 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw5458 = injectiveMoment H raw5458step0 := by
      have heq : raw5458step0 = raw5458.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5458).symm
    injectiveMoment H raw5458step0 = injectiveMoment H raw5458step1 := by
      have heq : raw5458step1 = (fun i j => raw5458step0 (permutation6 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5458step0 permutation6 permutation2
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical187
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical5990 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw5990 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw5990 = injectiveMoment H raw5990step0 := by
      have heq : raw5990step0 = raw5990.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw5990).symm
    injectiveMoment H raw5990step0 = injectiveMoment H raw5990step1 := by
      have heq : raw5990step1 = (fun i j => raw5990step0 (permutation7 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw5990step0 permutation7 permutation2
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical215
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical6880 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw6880 = injectiveMoment H node63 := by
  calc
    injectiveMoment H raw6880 = injectiveMoment H raw6880step0 := by
      have heq : raw6880step0 = (fun i j => raw6880 (permutation4 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw6880 permutation4 permutation3
    _ = injectiveMoment H node63 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical233
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7459 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw7459 = injectiveMoment H node58 := by
  calc
    injectiveMoment H raw7459 = injectiveMoment H raw7459step0 := by
      have heq : raw7459step0 = -raw7459 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw7459).symm
    injectiveMoment H raw7459step0 = injectiveMoment H raw7459step1 := by
      have heq : raw7459step1 = (fun i j => raw7459step0 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7459step0 permutation8 permutation4
    _ = injectiveMoment H node58 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical241
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7718 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7718 = injectiveMoment H node5 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical250
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8005 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8005 = injectiveMoment H node3 := by
  calc
    injectiveMoment H raw8005 = injectiveMoment H raw8005step0 := by
      have hz : ∀ i, raw8005 i (permutation3 0) = 0 := by decide +kernel
      have heq : raw8005step0 = (fun i j => raw8005 i (permutation3 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8005 permutation3 hz
    _ = injectiveMoment H node3 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical256
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8215 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8215 = injectiveMoment H node4 := by
  calc
    injectiveMoment H raw8215 = injectiveMoment H raw8215step0 := by
      have hz : ∀ i, raw8215 i (permutation3 0) = 0 := by decide +kernel
      have heq : raw8215step0 = (fun i j => raw8215 i (permutation3 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8215 permutation3 hz
    _ = injectiveMoment H node4 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical279
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8946 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8946 = injectiveMoment H node0 := by
  calc
    injectiveMoment H raw8946 = injectiveMoment H raw8946step0 := by
      have hz : ∀ j, raw8946 (permutation0 0) j = 0 := by decide +kernel
      have heq : raw8946step0 = (fun i j => raw8946 (permutation0 i.succ) j) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw8946 permutation0 hz
    injectiveMoment H raw8946step0 = injectiveMoment H raw8946step1 := by
      have hz : ∀ i, raw8946step0 i (permutation2 0) = 0 := by decide +kernel
      have heq : raw8946step1 = (fun i j => raw8946step0 i (permutation2 j.succ)) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8946step0 permutation2 hz
    injectiveMoment H raw8946step1 = injectiveMoment H raw8946step2 := by
      have hz : ∀ i, raw8946step1 i (permutation0 0) = 0 := by decide +kernel
      have heq : raw8946step2 = (fun i j => raw8946step1 i (permutation0 j.succ)) := by ext i j; fin_cases i
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8946step1 permutation0 hz
    _ = injectiveMoment H node0 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical180 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw180 = injectiveMoment H node9 := by
  calc
    injectiveMoment H raw180 = injectiveMoment H raw180step0 := by
      have heq : raw180step0 = raw180.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw180).symm
    _ = injectiveMoment H node9 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical208 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw208 = injectiveMoment H node16 := by
  rfl

theorem canonical211 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw211 = injectiveMoment H node8 := by
  rfl

theorem canonical214 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw214 = injectiveMoment H node9 := by
  rfl

theorem canonical215 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw215 = injectiveMoment H node2 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound0
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound0 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node0 = Sparse.eval value0 (momentVector H) := by
  have hc : momentVector H 0 = injectiveMoment H node0 := rfl
  simp [value0, Sparse.eval, hc]

theorem sound2 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node2 = Sparse.eval value2 (momentVector H) := by
  have hc : momentVector H 6 = injectiveMoment H node2 := rfl
  simp [value2, Sparse.eval, hc]

theorem sound3 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node3 = Sparse.eval value3 (momentVector H) := by
  have hc : momentVector H 2 = injectiveMoment H node3 := rfl
  simp [value3, Sparse.eval, hc]

theorem sound4 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node4 = Sparse.eval value4 (momentVector H) := by
  have hc : momentVector H 1 = injectiveMoment H node4 := rfl
  simp [value4, Sparse.eval, hc]

theorem sound5 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node5 = Sparse.eval value5 (momentVector H) := by
  have heq : pivotMatrix5 = (fun u v => node5 (pivotPermutation5 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node5 = injectiveMoment H pivotMatrix5 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix5 0 = Pi.single (1 : Fin 2) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 1 < 6) hH pivotMatrix5 1 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix5 (0 : Fin 1)) =
      Sparse.eval value0 (momentVector H) := by
    have heq : mergeFirst pivotMatrix5 (0 : Fin 1) = raw8946 := by ext i j; fin_cases i; fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical8946 hH).trans (sound0 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (5 : ℝ) * injectiveMoment H node5 + (injectiveMoment H (mergeFirst pivotMatrix5 (0 : Fin 1))) = 0 at hc
  rw [hm0] at hc
  norm_num [value5, value0, Sparse.eval] at hc ⊢
  linarith

theorem sound8 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node8 = Sparse.eval value8 (momentVector H) := by
  have heq : pivotMatrix8 = (fun u v => node8 (pivotPermutation8 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node8 = injectiveMoment H pivotMatrix8 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix8 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix8 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix8 (0 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix8 (0 : Fin 2) = raw926 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical926 hH).trans (sound3 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix8 (1 : Fin 2)) =
      Sparse.eval value2 (momentVector H) := by
    have heq : mergeFirst pivotMatrix8 (1 : Fin 2) = raw215 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical215 hH).trans (sound2 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node8 + (injectiveMoment H (mergeFirst pivotMatrix8 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix8 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value8, value2, value3, Sparse.eval] at hc ⊢
  linarith

theorem sound9 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node9 = Sparse.eval value9 (momentVector H) := by
  have hc : momentVector H 5 = injectiveMoment H node9 := rfl
  simp [value9, Sparse.eval, hc]

theorem sound10 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node10 = Sparse.eval value10 (momentVector H) := by
  have heq : pivotMatrix10 = (fun u v => node10 (pivotPermutation10 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node10 = injectiveMoment H pivotMatrix10 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix10 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix10 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix10 (0 : Fin 2)) =
      Sparse.eval value4 (momentVector H) := by
    have heq : mergeFirst pivotMatrix10 (0 : Fin 2) = raw5210 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5210 hH).trans (sound4 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix10 (1 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix10 (1 : Fin 2) = raw926 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical926 hH).trans (sound3 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node10 + (injectiveMoment H (mergeFirst pivotMatrix10 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix10 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value10, value3, value4, Sparse.eval] at hc ⊢
  linarith

theorem sound11 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node11 = Sparse.eval value11 (momentVector H) := by
  have heq : pivotMatrix11 = (fun u v => node11 (pivotPermutation11 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node11 = injectiveMoment H pivotMatrix11 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix11 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix11 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix11 (0 : Fin 2)) =
      Sparse.eval value5 (momentVector H) := by
    have heq : mergeFirst pivotMatrix11 (0 : Fin 2) = raw7718 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7718 hH).trans (sound5 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix11 (1 : Fin 2)) =
      Sparse.eval value4 (momentVector H) := by
    have heq : mergeFirst pivotMatrix11 (1 : Fin 2) = raw5210 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5210 hH).trans (sound4 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node11 + (injectiveMoment H (mergeFirst pivotMatrix11 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix11 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value11, value4, value5, Sparse.eval] at hc ⊢
  linarith

theorem sound16 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node16 = Sparse.eval value16 (momentVector H) := by
  have heq : pivotMatrix16 = (fun u v => node16 (pivotPermutation16 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node16 = injectiveMoment H pivotMatrix16 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix16 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix16 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix16 (0 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix16 (0 : Fin 3) = raw917 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical917 hH).trans (sound10 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix16 (1 : Fin 3)) =
      Sparse.eval value9 (momentVector H) := by
    have heq : mergeFirst pivotMatrix16 (1 : Fin 3) = raw214 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical214 hH).trans (sound9 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix16 (2 : Fin 3)) =
      Sparse.eval value8 (momentVector H) := by
    have heq : mergeFirst pivotMatrix16 (2 : Fin 3) = raw211 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical211 hH).trans (sound8 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node16 + (injectiveMoment H (mergeFirst pivotMatrix16 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix16 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix16 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value16, value10, value8, value9, Sparse.eval] at hc ⊢
  linarith

theorem sound25 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node25 = Sparse.eval value25 (momentVector H) := by
  have heq : pivotMatrix25 = (fun u v => node25 (pivotPermutation25 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node25 = injectiveMoment H pivotMatrix25 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix25 0 = Pi.single (1 : Fin 2) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix25 1 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix25 (0 : Fin 3)) =
      Sparse.eval value9 (momentVector H) := by
    have heq : mergeFirst pivotMatrix25 (0 : Fin 3) = raw214 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical214 hH).trans (sound9 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix25 (1 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix25 (1 : Fin 3) = raw917 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical917 hH).trans (sound10 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix25 (2 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix25 (2 : Fin 3) = raw924 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical924 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node25 + (injectiveMoment H (mergeFirst pivotMatrix25 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix25 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix25 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value25, value10, value9, Sparse.eval] at hc ⊢
  linarith

theorem sound26 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node26 = Sparse.eval value26 (momentVector H) := by
  have heq : pivotMatrix26 = (fun u v => node26 (pivotPermutation26 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node26 = injectiveMoment H pivotMatrix26 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix26 0 = Pi.single (0 : Fin 2) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix26 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix26 (0 : Fin 3)) =
      Sparse.eval value11 (momentVector H) := by
    have heq : mergeFirst pivotMatrix26 (0 : Fin 3) = raw5199 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5199 hH).trans (sound11 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix26 (1 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix26 (1 : Fin 3) = raw924 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical924 hH).trans (sound10 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix26 (2 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix26 (2 : Fin 3) = raw917 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical917 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node26 + (injectiveMoment H (mergeFirst pivotMatrix26 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix26 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix26 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value26, value10, value11, Sparse.eval] at hc ⊢
  linarith

theorem sound31 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node31 = Sparse.eval value31 (momentVector H) := by
  have hc : momentVector H 7 = injectiveMoment H node31 := rfl
  simp [value31, Sparse.eval, hc]

theorem sound32 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node32 = Sparse.eval value32 (momentVector H) := by
  have hc : momentVector H 35 = injectiveMoment H node32 := rfl
  simp [value32, Sparse.eval, hc]

theorem sound36 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node36 = Sparse.eval value36 (momentVector H) := by
  have hc : momentVector H 3 = injectiveMoment H node36 := rfl
  simp [value36, Sparse.eval, hc]

theorem sound37 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node37 = Sparse.eval value37 (momentVector H) := by
  have hc : momentVector H 13 = injectiveMoment H node37 := rfl
  simp [value37, Sparse.eval, hc]

theorem sound52 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node52 = Sparse.eval value52 (momentVector H) := by
  have heq : pivotMatrix52 = (fun u v => node52.transpose (pivotPermutation52 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node52 = injectiveMoment H pivotMatrix52 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
    rw [injectiveMoment_transpose]
  have hshape : pivotMatrix52 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix52 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix52 (0 : Fin 2)) =
      Sparse.eval value9 (momentVector H) := by
    have heq : mergeFirst pivotMatrix52 (0 : Fin 2) = raw180 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical180 hH).trans (sound9 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix52 (1 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix52 (1 : Fin 2) = raw841 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical841 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node52 + (injectiveMoment H (mergeFirst pivotMatrix52 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix52 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value52, value10, value9, Sparse.eval] at hc ⊢
  linarith

theorem sound57 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node57 = Sparse.eval value57 (momentVector H) := by
  have heq : pivotMatrix57 = (fun u v => node57 (pivotPermutation57 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node57 = injectiveMoment H pivotMatrix57 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix57 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix57 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix57 (0 : Fin 2)) =
      Sparse.eval value4 (momentVector H) := by
    have heq : mergeFirst pivotMatrix57 (0 : Fin 2) = raw8215 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical8215 hH).trans (sound4 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix57 (1 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix57 (1 : Fin 2) = raw5990 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5990 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node57 + (injectiveMoment H (mergeFirst pivotMatrix57 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix57 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value57, value10, value4, Sparse.eval] at hc ⊢
  linarith

theorem sound58 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node58 = Sparse.eval value58 (momentVector H) := by
  have heq : pivotMatrix58 = (fun u v => node58 (pivotPermutation58 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node58 = injectiveMoment H pivotMatrix58 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix58 0 = Pi.single (0 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix58 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix58 (0 : Fin 2)) =
      Sparse.eval value3 (momentVector H) := by
    have heq : mergeFirst pivotMatrix58 (0 : Fin 2) = raw8005 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical8005 hH).trans (sound3 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix58 (1 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix58 (1 : Fin 2) = raw5990 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5990 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node58 + (injectiveMoment H (mergeFirst pivotMatrix58 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix58 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value58, value10, value3, Sparse.eval] at hc ⊢
  linarith

theorem sound63 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node63 = Sparse.eval value63 (momentVector H) := by
  have heq : pivotMatrix63 = (fun u v => node63.transpose (pivotPermutation63 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node63 = injectiveMoment H pivotMatrix63 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
    rw [injectiveMoment_transpose]
  have hshape : pivotMatrix63 0 = Pi.single (2 : Fin 3) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 2 < 6) hH pivotMatrix63 2 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix63 (0 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix63 (0 : Fin 2) = raw5458 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical5458 hH).trans (sound10 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix63 (1 : Fin 2)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix63 (1 : Fin 2) = raw7977 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7977 hH).trans (sound10 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (4 : ℝ) * injectiveMoment H node63 + (injectiveMoment H (mergeFirst pivotMatrix63 (0 : Fin 2)) + (injectiveMoment H (mergeFirst pivotMatrix63 (1 : Fin 2)))) = 0 at hc
  rw [hm0, hm1] at hc
  norm_num [value63, value10, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical129
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4147 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4147 = injectiveMoment H node37 := by
  calc
    injectiveMoment H raw4147 = injectiveMoment H raw4147step0 := by
      have heq : raw4147step0 = -raw4147 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4147).symm
    injectiveMoment H raw4147step0 = injectiveMoment H raw4147step1 := by
      have heq : raw4147step1 = (fun i j => raw4147step0 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4147step0 permutation8 permutation4
    _ = injectiveMoment H node37 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical240
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7685 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7685 = injectiveMoment H node11 := by
  calc
    injectiveMoment H raw7685 = injectiveMoment H raw7685step0 := by
      have hz : ∀ j, raw7685 (permutation27 0) j = 0 := by decide +kernel
      have heq : raw7685step0 = (fun i j => raw7685 (permutation27 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7685 permutation27 hz
    injectiveMoment H raw7685step0 = injectiveMoment H raw7685step1 := by
      have heq : raw7685step1 = (fun i j => raw7685step0 (permutation7 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7685step0 permutation7 permutation2
    _ = injectiveMoment H node11 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical44
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical1435 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw1435 = injectiveMoment H node31 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound1
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound118 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node118 = Sparse.eval value118 (momentVector H) := by
  have heq : pivotMatrix118 = (fun u v => node118 (pivotPermutation118 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node118 = injectiveMoment H pivotMatrix118 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix118 0 = Pi.single (1 : Fin 2) 1 - Pi.single 0 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix118 1 0 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix118 (0 : Fin 4)) =
      Sparse.eval value16 (momentVector H) := by
    have heq : mergeFirst pivotMatrix118 (0 : Fin 4) = raw208 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical208 hH).trans (sound16 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix118 (1 : Fin 4)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix118 (1 : Fin 4) = raw895 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical895 hH).trans (sound10 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix118 (2 : Fin 4)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix118 (2 : Fin 4) = raw909 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical909 hH).trans (sound10 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix118 (3 : Fin 4)) =
      Sparse.eval value26 (momentVector H) := by
    have heq : mergeFirst pivotMatrix118 (3 : Fin 4) = raw914 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical914 hH).trans (sound26 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node118 + (injectiveMoment H (mergeFirst pivotMatrix118 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix118 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix118 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix118 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value118, value10, value16, value26, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical153
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4901 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4901 = injectiveMoment H node198 := by
  calc
    injectiveMoment H raw4901 = injectiveMoment H raw4901step0 := by
      have heq : raw4901step0 = -raw4901 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4901).symm
    injectiveMoment H raw4901step0 = injectiveMoment H raw4901step1 := by
      have heq : raw4901step1 = (fun i j => raw4901step0 (permutation32 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4901step0 permutation32 permutation3
    _ = injectiveMoment H node198 := by rfl

theorem canonical4906 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4906 = injectiveMoment H node223 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical155
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4961 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw4961 = injectiveMoment H node225 := by
  calc
    injectiveMoment H raw4961 = injectiveMoment H raw4961step0 := by
      have heq : raw4961step0 = (fun i j => raw4961 (permutation12 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4961 permutation12 permutation4
    _ = injectiveMoment H node225 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical212
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical6789 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw6789 = injectiveMoment H node52 := by
  calc
    injectiveMoment H raw6789 = injectiveMoment H raw6789step0 := by
      have heq : raw6789step0 = -raw6789 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw6789).symm
    injectiveMoment H raw6789step0 = injectiveMoment H raw6789step1 := by
      have heq : raw6789step1 = (fun i j => raw6789step0 (permutation8 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw6789step0 permutation8 permutation3
    _ = injectiveMoment H node52 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical231
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7404 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw7404 = injectiveMoment H node280 := by
  calc
    injectiveMoment H raw7404 = injectiveMoment H raw7404step0 := by
      have heq : raw7404step0 = -raw7404 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw7404).symm
    injectiveMoment H raw7404step0 = injectiveMoment H raw7404step1 := by
      have heq : raw7404step1 = (fun i j => raw7404step0 (permutation32 i) (permutation3 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7404step0 permutation32 permutation3
    _ = injectiveMoment H node280 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical88
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical2823 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw2823 = injectiveMoment H node57 := by
  calc
    injectiveMoment H raw2823 = injectiveMoment H raw2823step0 := by
      have heq : raw2823step0 = (fun i j => raw2823 (permutation4 i) (permutation5 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw2823 permutation4 permutation5
    _ = injectiveMoment H node57 := by rfl

theorem canonical2845 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw2845 = injectiveMoment H node36 := by
  rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical130
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical4162 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw4162 = injectiveMoment H node32 := by
  calc
    injectiveMoment H raw4162 = injectiveMoment H raw4162step0 := by
      have heq : raw4162step0 = raw4162.transpose := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_transpose H raw4162).symm
    injectiveMoment H raw4162step0 = injectiveMoment H raw4162step1 := by
      have heq : raw4162step1 = -raw4162step0 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw4162step0).symm
    injectiveMoment H raw4162step1 = injectiveMoment H raw4162step2 := by
      have heq : raw4162step2 = (fun i j => raw4162step1 (permutation8 i) (permutation4 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw4162step1 permutation8 permutation4
    _ = injectiveMoment H node32 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound2
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound169 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node169 = Sparse.eval value169 (momentVector H) := by
  have heq : pivotMatrix169 = (fun u v => node169 (pivotPermutation169 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node169 = injectiveMoment H pivotMatrix169 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix169 0 = Pi.single (2 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix169 2 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix169 (0 : Fin 3)) =
      Sparse.eval value31 (momentVector H) := by
    have heq : mergeFirst pivotMatrix169 (0 : Fin 3) = raw1435 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical1435 hH).trans (sound31 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix169 (1 : Fin 3)) =
      Sparse.eval value57 (momentVector H) := by
    have heq : mergeFirst pivotMatrix169 (1 : Fin 3) = raw2823 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical2823 hH).trans (sound57 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix169 (2 : Fin 3)) =
      Sparse.eval value36 (momentVector H) := by
    have heq : mergeFirst pivotMatrix169 (2 : Fin 3) = raw2845 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical2845 hH).trans (sound36 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node169 + (injectiveMoment H (mergeFirst pivotMatrix169 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix169 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix169 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value169, value31, value36, value57, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound3
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound198 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node198 = Sparse.eval value198 (momentVector H) := by
  have hc : momentVector H 54 = injectiveMoment H node198 := rfl
  simp [value198, Sparse.eval, hc]

theorem sound214 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node214 = Sparse.eval value214 (momentVector H) := by
  have heq : pivotMatrix214 = (fun u v => node214 (pivotPermutation214 u) v) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hmoment : injectiveMoment H node214 = injectiveMoment H pivotMatrix214 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix214 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix214 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix214 (0 : Fin 3)) =
      Sparse.eval value58 (momentVector H) := by
    have heq : mergeFirst pivotMatrix214 (0 : Fin 3) = raw7459 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical7459 hH).trans (sound58 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix214 (1 : Fin 3)) =
      Sparse.eval value32 (momentVector H) := by
    have heq : mergeFirst pivotMatrix214 (1 : Fin 3) = raw4162 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical4162 hH).trans (sound32 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix214 (2 : Fin 3)) =
      Sparse.eval value37 (momentVector H) := by
    have heq : mergeFirst pivotMatrix214 (2 : Fin 3) = raw4147 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    rw [heq]
    exact (canonical4147 hH).trans (sound37 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node214 + (injectiveMoment H (mergeFirst pivotMatrix214 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix214 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix214 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value214, value32, value37, value58, Sparse.eval] at hc ⊢
  linarith

theorem sound223 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node223 = Sparse.eval value223 (momentVector H) := by
  have hc : momentVector H 56 = injectiveMoment H node223 := rfl
  simp [value223, Sparse.eval, hc]

theorem sound225 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H node225 = Sparse.eval value225 (momentVector H) := by
  have hc : momentVector H 228 = injectiveMoment H node225 := rfl
  simp [value225, Sparse.eval, hc]

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical267
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8560 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8560 = injectiveMoment H node10 := by
  calc
    injectiveMoment H raw8560 = injectiveMoment H raw8560step0 := by
      have hz : ∀ i, raw8560 i (permutation3 0) = 0 := by decide +kernel
      have heq : raw8560step0 = (fun i j => raw8560 i (permutation3 j.succ)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_column (by decide) H raw8560 permutation3 hz
    injectiveMoment H raw8560step0 = injectiveMoment H raw8560step1 := by
      have heq : raw8560step1 = (fun i j => raw8560step0 (permutation7 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw8560step0 permutation7 permutation2
    _ = injectiveMoment H node10 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound4
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound280 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node280 = Sparse.eval value280 (momentVector H) := by
  have heq : pivotMatrix280 = (fun u v => node280 (pivotPermutation280 u) v) := by apply Matrix.ext; unfold pivotMatrix280 node280 pivotPermutation280; decide +kernel
  have hmoment : injectiveMoment H node280 = injectiveMoment H pivotMatrix280 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix280 0 = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 3 < 6) hH pivotMatrix280 0 2 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix280 (0 : Fin 3)) =
      Sparse.eval value10 (momentVector H) := by
    have heq : mergeFirst pivotMatrix280 (0 : Fin 3) = raw8560 := by apply Matrix.ext; unfold mergeFirst pivotMatrix280 raw8560; decide +kernel
    rw [heq]
    exact (canonical8560 hH).trans (sound10 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix280 (1 : Fin 3)) =
      Sparse.eval value63 (momentVector H) := by
    have heq : mergeFirst pivotMatrix280 (1 : Fin 3) = raw6880 := by apply Matrix.ext; unfold mergeFirst pivotMatrix280 raw6880; decide +kernel
    rw [heq]
    exact (canonical6880 hH).trans (sound63 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix280 (2 : Fin 3)) =
      Sparse.eval value52 (momentVector H) := by
    have heq : mergeFirst pivotMatrix280 (2 : Fin 3) = raw6789 := by apply Matrix.ext; unfold mergeFirst pivotMatrix280 raw6789; decide +kernel
    rw [heq]
    exact (canonical6789 hH).trans (sound52 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (3 : ℝ) * injectiveMoment H node280 + (injectiveMoment H (mergeFirst pivotMatrix280 (0 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix280 (1 : Fin 3)) + (injectiveMoment H (mergeFirst pivotMatrix280 (2 : Fin 3))))) = 0 at hc
  rw [hm0, hm1, hm2] at hc
  norm_num [value280, value10, value52, value63, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Sound10
attribute [-simp] _root_.OAI.MUB6.Certificate.Integer.Sparse.eval_toRational _root_.OAI.MUB6.rowFourier_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

open scoped BigOperators

theorem sound698 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H node698 = Sparse.eval value698 (momentVector H) := by
  have heq : pivotMatrix698 = (fun u v => node698 (pivotPermutation698 u) v) := by apply Matrix.ext; unfold pivotMatrix698 node698 pivotPermutation698; decide +kernel
  have hmoment : injectiveMoment H node698 = injectiveMoment H pivotMatrix698 := by
    rw [heq]
    rw [injectiveMoment_row_permutation]
  have hshape : pivotMatrix698 0 = Pi.single (0 : Fin 3) 1 - Pi.single 1 1 := by exact funext (by decide +kernel)
  have hc := injectiveMoment_first_row_contraction (by decide : 4 < 6) hH pivotMatrix698 0 1 (by decide) hshape
  rw [← hmoment] at hc
  have hm0 : injectiveMoment H (mergeFirst pivotMatrix698 (0 : Fin 4)) =
      Sparse.eval value280 (momentVector H) := by
    have heq : mergeFirst pivotMatrix698 (0 : Fin 4) = raw7404 := by apply Matrix.ext; unfold mergeFirst pivotMatrix698 raw7404; decide +kernel
    rw [heq]
    exact (canonical7404 hH).trans (sound280 hH)
  have hm1 : injectiveMoment H (mergeFirst pivotMatrix698 (1 : Fin 4)) =
      Sparse.eval value225 (momentVector H) := by
    have heq : mergeFirst pivotMatrix698 (1 : Fin 4) = raw4961 := by apply Matrix.ext; unfold mergeFirst pivotMatrix698 raw4961; decide +kernel
    rw [heq]
    exact (canonical4961 hH).trans (sound225 hH)
  have hm2 : injectiveMoment H (mergeFirst pivotMatrix698 (2 : Fin 4)) =
      Sparse.eval value223 (momentVector H) := by
    have heq : mergeFirst pivotMatrix698 (2 : Fin 4) = raw4906 := by apply Matrix.ext; unfold mergeFirst pivotMatrix698 raw4906; decide +kernel
    rw [heq]
    exact (canonical4906 hH).trans (sound223 hH)
  have hm3 : injectiveMoment H (mergeFirst pivotMatrix698 (3 : Fin 4)) =
      Sparse.eval value198 (momentVector H) := by
    have heq : mergeFirst pivotMatrix698 (3 : Fin 4) = raw4901 := by apply Matrix.ext; unfold mergeFirst pivotMatrix698 raw4901; decide +kernel
    rw [heq]
    exact (canonical4901 hH).trans (sound198 hH)
  norm_num only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  change (2 : ℝ) * injectiveMoment H node698 + (injectiveMoment H (mergeFirst pivotMatrix698 (0 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix698 (1 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix698 (2 : Fin 4)) + (injectiveMoment H (mergeFirst pivotMatrix698 (3 : Fin 4)))))) = 0 at hc
  rw [hm0, hm1, hm2, hm3] at hc
  norm_num [value698, value198, value223, value225, value280, Sparse.eval] at hc ⊢
  linarith

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical457 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw457 = injectiveMoment H node223 := by
  calc
    injectiveMoment H raw457 = injectiveMoment H raw457step0 := by
      have heq : raw457step0 = -raw457 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw457).symm
    injectiveMoment H raw457step0 = injectiveMoment H raw457step1 := by
      have heq : raw457step1 = (fun i j => raw457step0 (permutation15 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw457step0 permutation15 permutation6
    _ = injectiveMoment H node223 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical242
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical7753 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw7753 = injectiveMoment H node11 := by
  calc
    injectiveMoment H raw7753 = injectiveMoment H raw7753step0 := by
      have hz : ∀ j, raw7753 (permutation27 0) j = 0 := by decide +kernel
      have heq : raw7753step0 = (fun i j => raw7753 (permutation27 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw7753 permutation27 hz
    injectiveMoment H raw7753step0 = injectiveMoment H raw7753step1 := by
      have heq : raw7753step1 = (fun i j => raw7753step0 (permutation5 i) (permutation2 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw7753step0 permutation5 permutation2
    _ = injectiveMoment H node11 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SingleGroup13
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singlePair231 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node231 node231Labels = Sparse.eval singlePairValue231 (familyPairVector B) := by
  have hp := single_label_three B hB node231
  have hl : node231Labels = (fun _ => (0 : Fin 1)) := by decide +kernel
  rw [← hl] at hp
  have hm0 : familyPairMoment B (groupedColumns node231 (EqualityPatterns.family3.label 0)) =
      Sparse.eval PairSemantics.value0 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node231 (EqualityPatterns.family3.label 0) = PairSemantics.raw7981 := by
      rw [groupedColumns_family3_0]
      apply Matrix.ext; unfold node231 PairSemantics.raw7981; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7981 hH).trans (PairSemantics.sound0 hH)
  have hm1 : familyPairMoment B (groupedColumns node231 (EqualityPatterns.family3.label 1)) =
      Sparse.eval PairSemantics.value25 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node231 (EqualityPatterns.family3.label 1) = PairSemantics.raw877 := by
      rw [groupedColumns_family3_1]
      apply Matrix.ext; unfold node231 PairSemantics.raw877; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical877 hH).trans (PairSemantics.sound25 hH)
  have hm2 : familyPairMoment B (groupedColumns node231 (EqualityPatterns.family3.label 2)) =
      Sparse.eval PairSemantics.value11 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node231 (EqualityPatterns.family3.label 2) = PairSemantics.raw9033 := by
      rw [groupedColumns_family3_2]
      apply Matrix.ext; unfold node231 PairSemantics.raw9033; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical9033 hH).trans (PairSemantics.sound11 hH)
  have hm3 : familyPairMoment B (groupedColumns node231 (EqualityPatterns.family3.label 3)) =
      Sparse.eval PairSemantics.value118 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node231 (EqualityPatterns.family3.label 3) = PairSemantics.raw867 := by
      rw [groupedColumns_family3_3]
      apply Matrix.ext; unfold node231 PairSemantics.raw867; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical867 hH).trans (PairSemantics.sound118 hH)
  have hm4 : familyPairMoment B (groupedColumns node231 (EqualityPatterns.family3.label 4)) =
      Sparse.eval PairSemantics.value698 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node231 (EqualityPatterns.family3.label 4) = PairSemantics.raw436 := by
      rw [groupedColumns_family3_4]
      apply Matrix.ext; unfold node231 PairSemantics.raw436; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical436 hH).trans (PairSemantics.sound698 hH)
  rw [hm0, hm1, hm2, hm3, hm4] at hp
  norm_num [singlePairValue231, PairSemantics.value0, PairSemantics.value11, PairSemantics.value25, PairSemantics.value118, PairSemantics.value698, Sparse.eval] at hp ⊢
  linarith only [hp]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical280
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical8979 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw8979 = injectiveMoment H node11 := by
  calc
    injectiveMoment H raw8979 = injectiveMoment H raw8979step0 := by
      have hz : ∀ j, raw8979 (permutation9 0) j = 0 := by decide +kernel
      have heq : raw8979step0 = (fun i j => raw8979 (permutation9 i.succ) j) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_delete_zero_row (by decide) H raw8979 permutation9 hz
    _ = injectiveMoment H node11 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SingleGroup14
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singlePair237 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node237 node237Labels = Sparse.eval singlePairValue237 (familyPairVector B) := by
  have hp := single_label_three B hB node237
  have hl : node237Labels = (fun _ => (0 : Fin 1)) := by decide +kernel
  rw [← hl] at hp
  have hm0 : familyPairMoment B (groupedColumns node237 (EqualityPatterns.family3.label 0)) =
      Sparse.eval PairSemantics.value0 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node237 (EqualityPatterns.family3.label 0) = PairSemantics.raw7980 := by
      rw [groupedColumns_family3_0]
      apply Matrix.ext; unfold node237 PairSemantics.raw7980; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7980 hH).trans (PairSemantics.sound0 hH)
  have hm1 : familyPairMoment B (groupedColumns node237 (EqualityPatterns.family3.label 1)) =
      Sparse.eval PairSemantics.value3 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node237 (EqualityPatterns.family3.label 1) = PairSemantics.raw887 := by
      rw [groupedColumns_family3_1]
      apply Matrix.ext; unfold node237 PairSemantics.raw887; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical887 hH).trans (PairSemantics.sound3 hH)
  have hm2 : familyPairMoment B (groupedColumns node237 (EqualityPatterns.family3.label 2)) =
      Sparse.eval PairSemantics.value11 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node237 (EqualityPatterns.family3.label 2) = PairSemantics.raw9032 := by
      rw [groupedColumns_family3_2]
      apply Matrix.ext; unfold node237 PairSemantics.raw9032; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical9032 hH).trans (PairSemantics.sound11 hH)
  have hm3 : familyPairMoment B (groupedColumns node237 (EqualityPatterns.family3.label 3)) =
      Sparse.eval PairSemantics.value25 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node237 (EqualityPatterns.family3.label 3) = PairSemantics.raw872 := by
      rw [groupedColumns_family3_3]
      apply Matrix.ext; unfold node237 PairSemantics.raw872; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical872 hH).trans (PairSemantics.sound25 hH)
  have hm4 : familyPairMoment B (groupedColumns node237 (EqualityPatterns.family3.label 4)) =
      Sparse.eval PairSemantics.value214 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node237 (EqualityPatterns.family3.label 4) = PairSemantics.raw442 := by
      rw [groupedColumns_family3_4]
      apply Matrix.ext; unfold node237 PairSemantics.raw442; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical442 hH).trans (PairSemantics.sound214 hH)
  rw [hm0, hm1, hm2, hm3, hm4] at hp
  norm_num [singlePairValue237, PairSemantics.value0, PairSemantics.value3, PairSemantics.value11, PairSemantics.value25, PairSemantics.value214, Sparse.eval] at hp ⊢
  linarith only [hp]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SingleGroup15
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singlePair252 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node252 node252Labels = Sparse.eval singlePairValue252 (familyPairVector B) := by
  have hp := single_label_three B hB node252
  have hl : node252Labels = (fun _ => (0 : Fin 1)) := by decide +kernel
  rw [← hl] at hp
  have hm0 : familyPairMoment B (groupedColumns node252 (EqualityPatterns.family3.label 0)) =
      Sparse.eval PairSemantics.value0 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node252 (EqualityPatterns.family3.label 0) = PairSemantics.raw7980 := by
      rw [groupedColumns_family3_0]
      apply Matrix.ext
      unfold node252 PairSemantics.raw7980
      decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7980 hH).trans (PairSemantics.sound0 hH)
  have hm1 : familyPairMoment B (groupedColumns node252 (EqualityPatterns.family3.label 1)) =
      Sparse.eval PairSemantics.value26 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node252 (EqualityPatterns.family3.label 1) = PairSemantics.raw914 := by
      rw [groupedColumns_family3_1]
      apply Matrix.ext
      unfold node252 PairSemantics.raw914
      decide +kernel
    rw [heq]
    exact (PairSemantics.canonical914 hH).trans (PairSemantics.sound26 hH)
  have hm2 : familyPairMoment B (groupedColumns node252 (EqualityPatterns.family3.label 2)) =
      Sparse.eval PairSemantics.value11 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node252 (EqualityPatterns.family3.label 2) = PairSemantics.raw8979 := by
      rw [groupedColumns_family3_2]
      apply Matrix.ext
      unfold node252 PairSemantics.raw8979
      decide +kernel
    rw [heq]
    exact (PairSemantics.canonical8979 hH).trans (PairSemantics.sound11 hH)
  have hm3 : familyPairMoment B (groupedColumns node252 (EqualityPatterns.family3.label 3)) =
      Sparse.eval PairSemantics.value25 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node252 (EqualityPatterns.family3.label 3) = PairSemantics.raw872 := by
      rw [groupedColumns_family3_3]
      apply Matrix.ext
      unfold node252 PairSemantics.raw872
      decide +kernel
    rw [heq]
    exact (PairSemantics.canonical872 hH).trans (PairSemantics.sound25 hH)
  have hm4 : familyPairMoment B (groupedColumns node252 (EqualityPatterns.family3.label 4)) =
      Sparse.eval PairSemantics.value223 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node252 (EqualityPatterns.family3.label 4) = PairSemantics.raw457 := by
      rw [groupedColumns_family3_4]
      apply Matrix.ext
      unfold node252 PairSemantics.raw457
      decide +kernel
    rw [heq]
    exact (PairSemantics.canonical457 hH).trans (PairSemantics.sound223 hH)
  rw [hm0, hm1, hm2, hm3, hm4] at hp
  norm_num [singlePairValue252, PairSemantics.value0, PairSemantics.value11, PairSemantics.value25, PairSemantics.value26, PairSemantics.value223, Sparse.eval] at hp ⊢
  linarith only [hp]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical671 {H : CMatrix} (hH : IsHadamard H) :
    injectiveMoment H raw671 = injectiveMoment H node169 := by
  calc
    injectiveMoment H raw671 = injectiveMoment H raw671step0 := by
      have heq : raw671step0 = -raw671 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact (injectiveMoment_neg hH raw671).symm
    injectiveMoment H raw671step0 = injectiveMoment H raw671step1 := by
      have heq : raw671step1 = (fun i j => raw671step0 (permutation9 i) (permutation8 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw671step0 permutation9 permutation8
    _ = injectiveMoment H node169 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SingleGroup20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singlePair343 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node343 node343Labels = Sparse.eval singlePairValue343 (familyPairVector B) := by
  have hp := single_label_three B hB node343
  have hl : node343Labels = (fun _ => (0 : Fin 1)) := by decide +kernel
  rw [← hl] at hp
  have hm0 : familyPairMoment B (groupedColumns node343 (EqualityPatterns.family3.label 0)) =
      Sparse.eval PairSemantics.value0 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node343 (EqualityPatterns.family3.label 0) = PairSemantics.raw7980 := by
      rw [groupedColumns_family3_0]
      apply Matrix.ext; unfold node343 PairSemantics.raw7980; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7980 hH).trans (PairSemantics.sound0 hH)
  have hm1 : familyPairMoment B (groupedColumns node343 (EqualityPatterns.family3.label 1)) =
      Sparse.eval PairSemantics.value4 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node343 (EqualityPatterns.family3.label 1) = PairSemantics.raw5169 := by
      rw [groupedColumns_family3_1]
      apply Matrix.ext; unfold node343 PairSemantics.raw5169; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical5169 hH).trans (PairSemantics.sound4 hH)
  have hm2 : familyPairMoment B (groupedColumns node343 (EqualityPatterns.family3.label 2)) =
      Sparse.eval PairSemantics.value11 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node343 (EqualityPatterns.family3.label 2) = PairSemantics.raw7685 := by
      rw [groupedColumns_family3_2]
      apply Matrix.ext; unfold node343 PairSemantics.raw7685; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7685 hH).trans (PairSemantics.sound11 hH)
  have hm3 : familyPairMoment B (groupedColumns node343 (EqualityPatterns.family3.label 3)) =
      Sparse.eval PairSemantics.value25 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node343 (EqualityPatterns.family3.label 3) = PairSemantics.raw872 := by
      rw [groupedColumns_family3_3]
      apply Matrix.ext; unfold node343 PairSemantics.raw872; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical872 hH).trans (PairSemantics.sound25 hH)
  have hm4 : familyPairMoment B (groupedColumns node343 (EqualityPatterns.family3.label 4)) =
      Sparse.eval PairSemantics.value169 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node343 (EqualityPatterns.family3.label 4) = PairSemantics.raw671 := by
      rw [groupedColumns_family3_4]
      apply Matrix.ext; unfold node343 PairSemantics.raw671; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical671 hH).trans (PairSemantics.sound169 hH)
  rw [hm0, hm1, hm2, hm3, hm4] at hp
  norm_num [singlePairValue343, PairSemantics.value0, PairSemantics.value4, PairSemantics.value11, PairSemantics.value25, PairSemantics.value169, Sparse.eval] at hp ⊢
  linarith only [hp]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_PairSemantics_Canonical3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.PairSemantics

theorem canonical124 {H : CMatrix} (_hH : IsHadamard H) :
    injectiveMoment H raw124 = injectiveMoment H node225 := by
  calc
    injectiveMoment H raw124 = injectiveMoment H raw124step0 := by
      have heq : raw124step0 = (fun i j => raw124 (permutation20 i) (permutation6 j)) := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
      rw [heq]
      exact moment_permute H raw124 permutation20 permutation6
    _ = injectiveMoment H node225 := by rfl

end MUB6.Certificate.PairSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SingleGroup6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singlePair106 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node106 node106Labels = Sparse.eval singlePairValue106 (familyPairVector B) := by
  have hp := single_label_three B hB node106
  have hl : node106Labels = (fun _ => (0 : Fin 1)) := by decide +kernel
  rw [← hl] at hp
  have hm0 : familyPairMoment B (groupedColumns node106 (EqualityPatterns.family3.label 0)) =
      Sparse.eval PairSemantics.value0 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node106 (EqualityPatterns.family3.label 0) = PairSemantics.raw7980 := by
      rw [groupedColumns_family3_0]
      apply Matrix.ext; unfold node106 PairSemantics.raw7980; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7980 hH).trans (PairSemantics.sound0 hH)
  have hm1 : familyPairMoment B (groupedColumns node106 (EqualityPatterns.family3.label 1)) =
      Sparse.eval PairSemantics.value25 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node106 (EqualityPatterns.family3.label 1) = PairSemantics.raw872 := by
      rw [groupedColumns_family3_1]
      apply Matrix.ext; unfold node106 PairSemantics.raw872; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical872 hH).trans (PairSemantics.sound25 hH)
  have hm2 : familyPairMoment B (groupedColumns node106 (EqualityPatterns.family3.label 2)) =
      Sparse.eval PairSemantics.value11 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node106 (EqualityPatterns.family3.label 2) = PairSemantics.raw7753 := by
      rw [groupedColumns_family3_2]
      apply Matrix.ext; unfold node106 PairSemantics.raw7753; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical7753 hH).trans (PairSemantics.sound11 hH)
  have hm3 : familyPairMoment B (groupedColumns node106 (EqualityPatterns.family3.label 3)) =
      Sparse.eval PairSemantics.value16 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node106 (EqualityPatterns.family3.label 3) = PairSemantics.raw208 := by
      rw [groupedColumns_family3_3]
      apply Matrix.ext; unfold node106 PairSemantics.raw208; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical208 hH).trans (PairSemantics.sound16 hH)
  have hm4 : familyPairMoment B (groupedColumns node106 (EqualityPatterns.family3.label 4)) =
      Sparse.eval PairSemantics.value225 (familyPairVector B) := by
    apply familyPairMoment_of_pointwise B hB
    intro H hH
    have heq : groupedColumns node106 (EqualityPatterns.family3.label 4) = PairSemantics.raw124 := by
      rw [groupedColumns_family3_4]
      apply Matrix.ext; unfold node106 PairSemantics.raw124; decide +kernel
    rw [heq]
    exact (PairSemantics.canonical124 hH).trans (PairSemantics.sound225 hH)
  rw [hm0, hm1, hm2, hm3, hm4] at hp
  norm_num [singlePairValue106, PairSemantics.value0, PairSemantics.value11, PairSemantics.value16, PairSemantics.value25, PairSemantics.value225, Sparse.eval] at hp ⊢
  linarith only [hp]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Singletons22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singleton1444 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node1444 node1444Labels =
      -(5 : ℝ)⁻¹ * (mixedMoment B node106 node106Labels) := by
  have h := singleton_first (by decide : 1 < 6) B hB raw158 singletonSmall1444
    (by decide +kernel) (by decide +kernel)
  have hl : Fin.cases 0 (Fin.succ ∘ singletonSmall1444) = raw158Labels := by decide +kernel
  rw [hl, canonical158 B hB] at h
  have hc0 : mixedMoment B raw158 (Fin.cases (0 : Fin 1) singletonSmall1444) =
      mixedMoment B node106 node106Labels := by
    have ha : raw158 = raw159 := by apply Matrix.ext; unfold raw158 raw159; decide +kernel
    have hj : Fin.cases (0 : Fin 1) singletonSmall1444 = raw159Labels := by decide +kernel
    rw [ha, hj, canonical159 B hB]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  rw [hc0] at h
  exact h

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Singletons46
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singleton2968 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node2968 node2968Labels =
      -(5 : ℝ)⁻¹ * (mixedMoment B node343 node343Labels) := by
  have h := singleton_first (by decide : 1 < 6) B hB raw330 singletonSmall2968
    (by decide +kernel) (by decide +kernel)
  have hl : Fin.cases 0 (Fin.succ ∘ singletonSmall2968) = raw330Labels := by decide +kernel
  rw [hl, canonical330 B hB] at h
  have hc0 : mixedMoment B raw330 (Fin.cases (0 : Fin 1) singletonSmall2968) =
      mixedMoment B node343 node343Labels := by
    have ha : raw330 = raw331 := by apply Matrix.ext; unfold raw330 raw331; decide +kernel
    have hj : Fin.cases (0 : Fin 1) singletonSmall2968 = raw331Labels := by decide +kernel
    rw [ha, hj, canonical331 B hB]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  rw [hc0] at h
  exact h

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Singletons48
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singleton3095 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node3095 node3095Labels =
      -(5 : ℝ)⁻¹ * (mixedMoment B node237 node237Labels) := by
  have h := singleton_first (by decide : 1 < 6) B hB raw374 singletonSmall3095
    (by decide +kernel) (by decide +kernel)
  have hl : Fin.cases 0 (Fin.succ ∘ singletonSmall3095) = raw374Labels := by decide +kernel
  rw [hl, canonical374 B hB] at h
  have hc0 : mixedMoment B raw374 (Fin.cases (0 : Fin 1) singletonSmall3095) =
      mixedMoment B node237 node237Labels := by
    have ha : raw374 = raw375 := by apply Matrix.ext; unfold raw374 raw375; decide +kernel
    have hj : Fin.cases (0 : Fin 1) singletonSmall3095 = raw375Labels := by decide +kernel
    rw [ha, hj, canonical375 B hB]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  rw [hc0] at h
  exact h

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Singletons49
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem singleton3178 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node3178 node3178Labels =
      -(5 : ℝ)⁻¹ * (mixedMoment B node231 node231Labels) := by
  have h := singleton_first (by decide : 1 < 6) B hB raw424 singletonSmall3178
    (by decide +kernel) (by decide +kernel)
  have hl : Fin.cases 0 (Fin.succ ∘ singletonSmall3178) = raw424Labels := by decide +kernel
  rw [hl, canonical424 B hB] at h
  have hc0 : mixedMoment B raw424 (Fin.cases (0 : Fin 1) singletonSmall3178) =
      mixedMoment B node231 node231Labels := by
    have ha : raw424 = raw425 := by apply Matrix.ext; unfold raw424 raw425; decide +kernel
    have hj : Fin.cases (0 : Fin 1) singletonSmall3178 = raw425Labels := by decide +kernel
    rw [ha, hj, canonical425 B hB]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  rw [hc0] at h
  exact h

theorem singleton3188 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    mixedMoment B node3188 node3188Labels =
      -(5 : ℝ)⁻¹ * (mixedMoment B node252 node252Labels) := by
  have h := singleton_first (by decide : 1 < 6) B hB raw438 singletonSmall3188
    (by decide +kernel) (by decide +kernel)
  have hl : Fin.cases 0 (Fin.succ ∘ singletonSmall3188) = raw438Labels := by decide +kernel
  rw [hl, canonical438 B hB] at h
  have hc0 : mixedMoment B raw438 (Fin.cases (0 : Fin 1) singletonSmall3188) =
      mixedMoment B node252 node252Labels := by
    have ha : raw438 = raw439 := by apply Matrix.ext; unfold raw438 raw439; decide +kernel
    have hj : Fin.cases (0 : Fin 1) singletonSmall3188 = raw439Labels := by decide +kernel
    rw [ha, hj, canonical439 B hB]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  rw [hc0] at h
  exact h

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound106 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node106 node106Labels = Sparse.eval nodeValue106 (mixedVector B) := by
  calc
    _ = Sparse.eval singlePairValue106 (familyPairVector B) := singlePair106 B _hB
    _ = _ := by norm_num [singlePairValue106, nodeValue106, Sparse.eval, mixedVector] <;> ring

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound21
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound1371 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node1371 node1371Labels = Sparse.eval nodeValue1371 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 1371) = mixedMoment B node1371 node1371Labels := rfl
  simpa [nodeValue1371, Sparse.eval] using hc.symm

theorem sound1373 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node1373 node1373Labels = Sparse.eval nodeValue1373 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 1373) = mixedMoment B node1373 node1373Labels := rfl
  simpa [nodeValue1373, Sparse.eval] using hc.symm

theorem sound1374 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node1374 node1374Labels = Sparse.eval nodeValue1374 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 1374) = mixedMoment B node1374 node1374Labels := rfl
  simpa [nodeValue1374, Sparse.eval] using hc.symm

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound22
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound1444 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node1444 node1444Labels = Sparse.eval nodeValue1444 (mixedVector B) := by
  have h := singleton1444 B _hB
  rw [sound106 B _hB _hF] at h
  norm_num [nodeValue1444, nodeValue106, Sparse.eval] at h ⊢
  linarith only [h]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound3
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound231 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node231 node231Labels = Sparse.eval nodeValue231 (mixedVector B) := by
  calc
    _ = Sparse.eval singlePairValue231 (familyPairVector B) := singlePair231 B _hB
    _ = _ := by norm_num [singlePairValue231, nodeValue231, Sparse.eval, mixedVector] <;> ring

theorem sound237 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node237 node237Labels = Sparse.eval nodeValue237 (mixedVector B) := by
  calc
    _ = Sparse.eval singlePairValue237 (familyPairVector B) := singlePair237 B _hB
    _ = _ := by norm_num [singlePairValue237, nodeValue237, Sparse.eval, mixedVector] <;> ring

theorem sound252 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node252 node252Labels = Sparse.eval nodeValue252 (mixedVector B) := by
  calc
    _ = Sparse.eval singlePairValue252 (familyPairVector B) := singlePair252 B _hB
    _ = _ := by norm_num [singlePairValue252, nodeValue252, Sparse.eval, mixedVector] <;> ring

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound44
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound2867 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node2867 node2867Labels = Sparse.eval nodeValue2867 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 2867) = mixedMoment B node2867 node2867Labels := rfl
  simpa [nodeValue2867, Sparse.eval] using hc.symm

theorem sound2872 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node2872 node2872Labels = Sparse.eval nodeValue2872 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 2872) = mixedMoment B node2872 node2872Labels := rfl
  simpa [nodeValue2872, Sparse.eval] using hc.symm

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound5
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound343 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node343 node343Labels = Sparse.eval nodeValue343 (mixedVector B) := by
  calc
    _ = Sparse.eval singlePairValue343 (familyPairVector B) := singlePair343 B _hB
    _ = _ := by norm_num [singlePairValue343, nodeValue343, Sparse.eval, mixedVector] <;> ring

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound45
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound2887 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node2887 node2887Labels = Sparse.eval nodeValue2887 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 2887) = mixedMoment B node2887 node2887Labels := rfl
  simpa [nodeValue2887, Sparse.eval] using hc.symm

theorem sound2888 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node2888 node2888Labels = Sparse.eval nodeValue2888 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 2888) = mixedMoment B node2888 node2888Labels := rfl
  simpa [nodeValue2888, Sparse.eval] using hc.symm

theorem sound2889 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node2889 node2889Labels = Sparse.eval nodeValue2889 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 2889) = mixedMoment B node2889 node2889Labels := rfl
  simpa [nodeValue2889, Sparse.eval] using hc.symm

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound46
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound2968 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node2968 node2968Labels = Sparse.eval nodeValue2968 (mixedVector B) := by
  have h := singleton2968 B _hB
  rw [sound343 B _hB _hF] at h
  norm_num [nodeValue2968, nodeValue343, Sparse.eval] at h ⊢
  linarith only [h]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound48
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound3095 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3095 node3095Labels = Sparse.eval nodeValue3095 (mixedVector B) := by
  have h := singleton3095 B _hB
  rw [sound237 B _hB _hF] at h
  norm_num [nodeValue3095, nodeValue237, Sparse.eval] at h ⊢
  linarith only [h]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound49
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound3151 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3151 node3151Labels = Sparse.eval nodeValue3151 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 3151) = mixedMoment B node3151 node3151Labels := rfl
  simpa [nodeValue3151, Sparse.eval] using hc.symm

theorem sound3159 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3159 node3159Labels = Sparse.eval nodeValue3159 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 3159) = mixedMoment B node3159 node3159Labels := rfl
  simpa [nodeValue3159, Sparse.eval] using hc.symm

theorem sound3160 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3160 node3160Labels = Sparse.eval nodeValue3160 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 3160) = mixedMoment B node3160 node3160Labels := rfl
  simpa [nodeValue3160, Sparse.eval] using hc.symm

theorem sound3161 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3161 node3161Labels = Sparse.eval nodeValue3161 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 3161) = mixedMoment B node3161 node3161Labels := rfl
  simpa [nodeValue3161, Sparse.eval] using hc.symm

theorem sound3168 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3168 node3168Labels = Sparse.eval nodeValue3168 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 3168) = mixedMoment B node3168 node3168Labels := rfl
  simpa [nodeValue3168, Sparse.eval] using hc.symm

theorem sound3174 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3174 node3174Labels = Sparse.eval nodeValue3174 (mixedVector B) := by
  have hc : mixedVector B (Sum.inr 3174) = mixedMoment B node3174 node3174Labels := rfl
  simpa [nodeValue3174, Sparse.eval] using hc.symm

theorem sound3178 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3178 node3178Labels = Sparse.eval nodeValue3178 (mixedVector B) := by
  have h := singleton3178 B _hB
  rw [sound231 B _hB _hF] at h
  norm_num [nodeValue3178, nodeValue231, Sparse.eval] at h ⊢
  linarith only [h]

theorem sound3188 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3188 node3188Labels = Sparse.eval nodeValue3188 (mixedVector B) := by
  have h := singleton3188 B _hB
  rw [sound252 B _hB _hF] at h
  norm_num [nodeValue3188, nodeValue252, Sparse.eval] at h ⊢
  linarith only [h]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Zeros50
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem zero3216 (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3216 node3216Labels = 0 := by
  exact mixedMoment_order_one B hB node3216 node3216Labels 2
    (by decide +kernel) (by decide +kernel)

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sound50
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

theorem sound3216 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (_hF : AllTransitionsFourierZero B) :
    mixedMoment B node3216 node3216Labels = Sparse.eval nodeValue3216 (mixedVector B) := by
  simpa only [nodeValue3216, Sparse.eval_nil] using zero3216 B _hB _hF

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_SourceRules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6.Certificate.MixedSemantics

theorem offDiagSum_explicit (f : Coord → Coord → ℝ) :
    offDiagSum f =
      f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 +
      f 1 0 + f 1 2 + f 1 3 + f 1 4 + f 1 5 +
      f 2 0 + f 2 1 + f 2 3 + f 2 4 + f 2 5 +
      f 3 0 + f 3 1 + f 3 2 + f 3 4 + f 3 5 +
      f 4 0 + f 4 1 + f 4 2 + f 4 3 + f 4 5 +
      f 5 0 + f 5 1 + f 5 2 + f 5 3 + f 5 4 := by
  unfold offDiagSum
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero]
  simp only [Fin.succ, Nat.reduceAdd]
  ring_nf
  rfl

end MUB6.Certificate.MixedSemantics

end

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSemantics_Sources70
attribute [-simp] _root_.OAI.MUB6.TaoArithmetic.decode_encode _root_.OAI.MUB6.fixZeroPermutation_succ _root_.OAI.MUB6.fixZeroPermutation_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem sourceEq2260 (B : Fin 7 → Basis) (hB : IsMUBFamily B) :
    Integer.Sparse.eval sourceForm2260 (mixedVector B) = 0 := by
  have hm0 : mixedMoment B (tripleCharges (sourceA2260 + difference 0 1) (sourceB2260 + difference 1 0) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2968) := by
    have ha : (tripleCharges (sourceA2260 + difference 0 1) (sourceB2260 + difference 1 0) sourceC2260) = raw31109 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31109; decide +kernel
    rw [ha]
    exact (canonical31109 B hB).trans rfl
  have hm1 : mixedMoment B (tripleCharges (sourceA2260 + difference 0 2) (sourceB2260 + difference 2 0) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2867) := by
    have ha : (tripleCharges (sourceA2260 + difference 0 2) (sourceB2260 + difference 2 0) sourceC2260) = raw31110 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31110; decide +kernel
    rw [ha]
    exact (canonical31110 B hB).trans rfl
  have hm2 : mixedMoment B (tripleCharges (sourceA2260 + difference 0 3) (sourceB2260 + difference 3 0) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2867) := by
    have ha : (tripleCharges (sourceA2260 + difference 0 3) (sourceB2260 + difference 3 0) sourceC2260) = raw31111 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31111; decide +kernel
    rw [ha]
    exact (canonical31111 B hB).trans rfl
  have hm3 : mixedMoment B (tripleCharges (sourceA2260 + difference 0 4) (sourceB2260 + difference 4 0) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2889) := by
    have ha : (tripleCharges (sourceA2260 + difference 0 4) (sourceB2260 + difference 4 0) sourceC2260) = raw31112 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31112; decide +kernel
    rw [ha]
    exact (canonical31112 B hB).trans rfl
  have hm4 : mixedMoment B (tripleCharges (sourceA2260 + difference 0 5) (sourceB2260 + difference 5 0) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2888) := by
    have ha : (tripleCharges (sourceA2260 + difference 0 5) (sourceB2260 + difference 5 0) sourceC2260) = raw31113 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31113; decide +kernel
    rw [ha]
    exact (canonical31113 B hB).trans rfl
  have hm5 : mixedMoment B (tripleCharges (sourceA2260 + difference 1 0) (sourceB2260 + difference 0 1) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 1374) := by
    have ha : (tripleCharges (sourceA2260 + difference 1 0) (sourceB2260 + difference 0 1) sourceC2260) = raw31114 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31114; decide +kernel
    rw [ha]
    exact (canonical31114 B hB).trans rfl
  have hm6 : mixedMoment B (tripleCharges (sourceA2260 + difference 1 2) (sourceB2260 + difference 2 1) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3151) := by
    have ha : (tripleCharges (sourceA2260 + difference 1 2) (sourceB2260 + difference 2 1) sourceC2260) = raw31115 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31115; decide +kernel
    rw [ha]
    exact (canonical31115 B hB).trans rfl
  have hm7 : mixedMoment B (tripleCharges (sourceA2260 + difference 1 3) (sourceB2260 + difference 3 1) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3151) := by
    have ha : (tripleCharges (sourceA2260 + difference 1 3) (sourceB2260 + difference 3 1) sourceC2260) = raw31116 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31116; decide +kernel
    rw [ha]
    exact (canonical31116 B hB).trans rfl
  have hm8 : mixedMoment B (tripleCharges (sourceA2260 + difference 1 4) (sourceB2260 + difference 4 1) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3161) := by
    have ha : (tripleCharges (sourceA2260 + difference 1 4) (sourceB2260 + difference 4 1) sourceC2260) = raw31117 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31117; decide +kernel
    rw [ha]
    exact (canonical31117 B hB).trans rfl
  have hm9 : mixedMoment B (tripleCharges (sourceA2260 + difference 1 5) (sourceB2260 + difference 5 1) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3160) := by
    have ha : (tripleCharges (sourceA2260 + difference 1 5) (sourceB2260 + difference 5 1) sourceC2260) = raw31118 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31118; decide +kernel
    rw [ha]
    exact (canonical31118 B hB).trans rfl
  have hm10 : mixedMoment B (tripleCharges (sourceA2260 + difference 2 0) (sourceB2260 + difference 0 2) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 1371) := by
    have ha : (tripleCharges (sourceA2260 + difference 2 0) (sourceB2260 + difference 0 2) sourceC2260) = raw31119 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31119; decide +kernel
    rw [ha]
    exact (canonical31119 B hB).trans rfl
  have hm11 : mixedMoment B (tripleCharges (sourceA2260 + difference 2 1) (sourceB2260 + difference 1 2) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3206) := by
    have ha : (tripleCharges (sourceA2260 + difference 2 1) (sourceB2260 + difference 1 2) sourceC2260) = raw31120 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31120; decide +kernel
    rw [ha]
    exact (canonical31120 B hB).trans rfl
  have hm12 : mixedMoment B (tripleCharges (sourceA2260 + difference 2 3) (sourceB2260 + difference 3 2) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3168) := by
    have ha : (tripleCharges (sourceA2260 + difference 2 3) (sourceB2260 + difference 3 2) sourceC2260) = raw31121 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31121; decide +kernel
    rw [ha]
    exact (canonical31121 B hB).trans rfl
  have hm13 : mixedMoment B (tripleCharges (sourceA2260 + difference 2 4) (sourceB2260 + difference 4 2) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3174) := by
    have ha : (tripleCharges (sourceA2260 + difference 2 4) (sourceB2260 + difference 4 2) sourceC2260) = raw31122 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31122; decide +kernel
    rw [ha]
    exact (canonical31122 B hB).trans rfl
  have hm14 : mixedMoment B (tripleCharges (sourceA2260 + difference 2 5) (sourceB2260 + difference 5 2) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3159) := by
    have ha : (tripleCharges (sourceA2260 + difference 2 5) (sourceB2260 + difference 5 2) sourceC2260) = raw31123 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31123; decide +kernel
    rw [ha]
    exact (canonical31123 B hB).trans rfl
  have hm15 : mixedMoment B (tripleCharges (sourceA2260 + difference 3 0) (sourceB2260 + difference 0 3) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 1371) := by
    have ha : (tripleCharges (sourceA2260 + difference 3 0) (sourceB2260 + difference 0 3) sourceC2260) = raw31124 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31124; decide +kernel
    rw [ha]
    exact (canonical31124 B hB).trans rfl
  have hm16 : mixedMoment B (tripleCharges (sourceA2260 + difference 3 1) (sourceB2260 + difference 1 3) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3206) := by
    have ha : (tripleCharges (sourceA2260 + difference 3 1) (sourceB2260 + difference 1 3) sourceC2260) = raw31125 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31125; decide +kernel
    rw [ha]
    exact (canonical31125 B hB).trans rfl
  have hm17 : mixedMoment B (tripleCharges (sourceA2260 + difference 3 2) (sourceB2260 + difference 2 3) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3168) := by
    have ha : (tripleCharges (sourceA2260 + difference 3 2) (sourceB2260 + difference 2 3) sourceC2260) = raw31126 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31126; decide +kernel
    rw [ha]
    exact (canonical31126 B hB).trans rfl
  have hm18 : mixedMoment B (tripleCharges (sourceA2260 + difference 3 4) (sourceB2260 + difference 4 3) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3174) := by
    have ha : (tripleCharges (sourceA2260 + difference 3 4) (sourceB2260 + difference 4 3) sourceC2260) = raw31127 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31127; decide +kernel
    rw [ha]
    exact (canonical31127 B hB).trans rfl
  have hm19 : mixedMoment B (tripleCharges (sourceA2260 + difference 3 5) (sourceB2260 + difference 5 3) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3159) := by
    have ha : (tripleCharges (sourceA2260 + difference 3 5) (sourceB2260 + difference 5 3) sourceC2260) = raw31128 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31128; decide +kernel
    rw [ha]
    exact (canonical31128 B hB).trans rfl
  have hm20 : mixedMoment B (tripleCharges (sourceA2260 + difference 4 0) (sourceB2260 + difference 0 4) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 1373) := by
    have ha : (tripleCharges (sourceA2260 + difference 4 0) (sourceB2260 + difference 0 4) sourceC2260) = raw31129 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31129; decide +kernel
    rw [ha]
    exact (canonical31129 B hB).trans rfl
  have hm21 : mixedMoment B (tripleCharges (sourceA2260 + difference 4 1) (sourceB2260 + difference 1 4) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3095) := by
    have ha : (tripleCharges (sourceA2260 + difference 4 1) (sourceB2260 + difference 1 4) sourceC2260) = raw31130 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31130; decide +kernel
    rw [ha]
    exact (canonical31130 B hB).trans rfl
  have hm22 : mixedMoment B (tripleCharges (sourceA2260 + difference 4 2) (sourceB2260 + difference 2 4) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2872) := by
    have ha : (tripleCharges (sourceA2260 + difference 4 2) (sourceB2260 + difference 2 4) sourceC2260) = raw31131 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31131; decide +kernel
    rw [ha]
    exact (canonical31131 B hB).trans rfl
  have hm23 : mixedMoment B (tripleCharges (sourceA2260 + difference 4 3) (sourceB2260 + difference 3 4) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2872) := by
    have ha : (tripleCharges (sourceA2260 + difference 4 3) (sourceB2260 + difference 3 4) sourceC2260) = raw31132 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31132; decide +kernel
    rw [ha]
    exact (canonical31132 B hB).trans rfl
  have hm24 : mixedMoment B (tripleCharges (sourceA2260 + difference 4 5) (sourceB2260 + difference 5 4) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 2887) := by
    have ha : (tripleCharges (sourceA2260 + difference 4 5) (sourceB2260 + difference 5 4) sourceC2260) = raw31133 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31133; decide +kernel
    rw [ha]
    exact (canonical31133 B hB).trans rfl
  have hm25 : mixedMoment B (tripleCharges (sourceA2260 + difference 5 0) (sourceB2260 + difference 0 5) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 1444) := by
    have ha : (tripleCharges (sourceA2260 + difference 5 0) (sourceB2260 + difference 0 5) sourceC2260) = raw31134 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31134; decide +kernel
    rw [ha]
    exact (canonical31134 B hB).trans rfl
  have hm26 : mixedMoment B (tripleCharges (sourceA2260 + difference 5 1) (sourceB2260 + difference 1 5) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3216) := by
    have ha : (tripleCharges (sourceA2260 + difference 5 1) (sourceB2260 + difference 1 5) sourceC2260) = raw31135 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31135; decide +kernel
    rw [ha]
    exact (canonical31135 B hB).trans rfl
  have hm27 : mixedMoment B (tripleCharges (sourceA2260 + difference 5 2) (sourceB2260 + difference 2 5) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3178) := by
    have ha : (tripleCharges (sourceA2260 + difference 5 2) (sourceB2260 + difference 2 5) sourceC2260) = raw31136 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31136; decide +kernel
    rw [ha]
    exact (canonical31136 B hB).trans rfl
  have hm28 : mixedMoment B (tripleCharges (sourceA2260 + difference 5 3) (sourceB2260 + difference 3 5) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3178) := by
    have ha : (tripleCharges (sourceA2260 + difference 5 3) (sourceB2260 + difference 3 5) sourceC2260) = raw31137 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31137; decide +kernel
    rw [ha]
    exact (canonical31137 B hB).trans rfl
  have hm29 : mixedMoment B (tripleCharges (sourceA2260 + difference 5 4) (sourceB2260 + difference 4 5) sourceC2260) (![0, 1, 1] : Fin 3 → Fin 2) =
      mixedVector B (Sum.inr 3188) := by
    have ha : (tripleCharges (sourceA2260 + difference 5 4) (sourceB2260 + difference 4 5) sourceC2260) = raw31138 := by
      apply Matrix.ext; unfold tripleCharges sourceA2260 sourceB2260 sourceC2260 difference raw31138; decide +kernel
    rw [ha]
    exact (canonical31138 B hB).trans rfl
  have hs := mixedMoment_different B hB sourceA2260 sourceB2260 sourceC2260
    (0 : Fin 2) 1 1 (by decide)
  rw [offDiagSum_explicit] at hs
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, hm15, hm16, hm17, hm18, hm19, hm20, hm21, hm22, hm23, hm24, hm25, hm26, hm27, hm28, hm29] at hs
  norm_num [sourceForm2260, Integer.Sparse.eval]
  linarith only [hs]

end MUB6.Certificate.MixedSemantics

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSources_Arithmetic115
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSourceBridge

open MixedSemantics

theorem reindexCheck1847 : Integer.Sparse.reindex keyMap MixedData.row1847 = numericRow1847 := by decide +kernel

theorem numericCheck1847 (x : Master → ℝ) : Integer.Sparse.eval numericRow1847 x =
    (2160 : ℝ) * reducedSource1847 x := by
  norm_num [numericRow1847, reducedSource1847, Integer.Sparse.eval, Sparse.eval, nodeValue1371, nodeValue1373, nodeValue1374, nodeValue1444, nodeValue2867, nodeValue2872, nodeValue2887, nodeValue2888, nodeValue2889, nodeValue2968, nodeValue3095, nodeValue3151, nodeValue3159, nodeValue3160, nodeValue3161, nodeValue3168, nodeValue3174, nodeValue3178, nodeValue3188, nodeValue3206, nodeValue3216]
  ring

end MUB6.Certificate.MixedSourceBridge

end OAI
end

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_MixedSources_Rows115
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.MixedSourceBridge

open MixedSemantics

theorem reducedZero1847 (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    reducedSource1847 (mixedVector B) = 0 := by
  have h1371 : mixedVector B (Sum.inr 1371) = Sparse.eval nodeValue1371 (mixedVector B) := by
    change mixedMoment B node1371 node1371Labels = _
    exact sound1371 B hB hF
  have h1373 : mixedVector B (Sum.inr 1373) = Sparse.eval nodeValue1373 (mixedVector B) := by
    change mixedMoment B node1373 node1373Labels = _
    exact sound1373 B hB hF
  have h1374 : mixedVector B (Sum.inr 1374) = Sparse.eval nodeValue1374 (mixedVector B) := by
    change mixedMoment B node1374 node1374Labels = _
    exact sound1374 B hB hF
  have h1444 : mixedVector B (Sum.inr 1444) = Sparse.eval nodeValue1444 (mixedVector B) := by
    change mixedMoment B node1444 node1444Labels = _
    exact sound1444 B hB hF
  have h2867 : mixedVector B (Sum.inr 2867) = Sparse.eval nodeValue2867 (mixedVector B) := by
    change mixedMoment B node2867 node2867Labels = _
    exact sound2867 B hB hF
  have h2872 : mixedVector B (Sum.inr 2872) = Sparse.eval nodeValue2872 (mixedVector B) := by
    change mixedMoment B node2872 node2872Labels = _
    exact sound2872 B hB hF
  have h2887 : mixedVector B (Sum.inr 2887) = Sparse.eval nodeValue2887 (mixedVector B) := by
    change mixedMoment B node2887 node2887Labels = _
    exact sound2887 B hB hF
  have h2888 : mixedVector B (Sum.inr 2888) = Sparse.eval nodeValue2888 (mixedVector B) := by
    change mixedMoment B node2888 node2888Labels = _
    exact sound2888 B hB hF
  have h2889 : mixedVector B (Sum.inr 2889) = Sparse.eval nodeValue2889 (mixedVector B) := by
    change mixedMoment B node2889 node2889Labels = _
    exact sound2889 B hB hF
  have h2968 : mixedVector B (Sum.inr 2968) = Sparse.eval nodeValue2968 (mixedVector B) := by
    change mixedMoment B node2968 node2968Labels = _
    exact sound2968 B hB hF
  have h3095 : mixedVector B (Sum.inr 3095) = Sparse.eval nodeValue3095 (mixedVector B) := by
    change mixedMoment B node3095 node3095Labels = _
    exact sound3095 B hB hF
  have h3151 : mixedVector B (Sum.inr 3151) = Sparse.eval nodeValue3151 (mixedVector B) := by
    change mixedMoment B node3151 node3151Labels = _
    exact sound3151 B hB hF
  have h3159 : mixedVector B (Sum.inr 3159) = Sparse.eval nodeValue3159 (mixedVector B) := by
    change mixedMoment B node3159 node3159Labels = _
    exact sound3159 B hB hF
  have h3160 : mixedVector B (Sum.inr 3160) = Sparse.eval nodeValue3160 (mixedVector B) := by
    change mixedMoment B node3160 node3160Labels = _
    exact sound3160 B hB hF
  have h3161 : mixedVector B (Sum.inr 3161) = Sparse.eval nodeValue3161 (mixedVector B) := by
    change mixedMoment B node3161 node3161Labels = _
    exact sound3161 B hB hF
  have h3168 : mixedVector B (Sum.inr 3168) = Sparse.eval nodeValue3168 (mixedVector B) := by
    change mixedMoment B node3168 node3168Labels = _
    exact sound3168 B hB hF
  have h3174 : mixedVector B (Sum.inr 3174) = Sparse.eval nodeValue3174 (mixedVector B) := by
    change mixedMoment B node3174 node3174Labels = _
    exact sound3174 B hB hF
  have h3178 : mixedVector B (Sum.inr 3178) = Sparse.eval nodeValue3178 (mixedVector B) := by
    change mixedMoment B node3178 node3178Labels = _
    exact sound3178 B hB hF
  have h3188 : mixedVector B (Sum.inr 3188) = Sparse.eval nodeValue3188 (mixedVector B) := by
    change mixedMoment B node3188 node3188Labels = _
    exact sound3188 B hB hF
  have h3206 : mixedVector B (Sum.inr 3206) = Sparse.eval nodeValue3206 (mixedVector B) := by
    change mixedMoment B node3206 node3206Labels = _
    exact sound3206_e B hB hF
  have h3216 : mixedVector B (Sum.inr 3216) = Sparse.eval nodeValue3216 (mixedVector B) := by
    change mixedMoment B node3216 node3216Labels = _
    exact sound3216 B hB hF
  simpa only [sourceForm2260, Integer.Sparse.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Prod.fst, Prod.snd, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, h1371, h1373, h1374, h1444, h2867, h2872, h2887, h2888, h2889, h2968, h3095, h3151, h3159, h3160, h3161, h3168, h3174, h3178, h3188, h3206, h3216, reducedSource1847] using sourceEq2260 B hB

theorem rowSound1847_e_oai (B : Fin 7 → Basis) (hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    Integer.Sparse.eval MixedData.row1847 (numericVector B) = 0 := by
  rw [integer_eval_numericVector, reindexCheck1847, numericCheck1847, reducedZero1847 B hB hF, mul_zero]

end MUB6.Certificate.MixedSourceBridge

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.MixedSourceBridge.rowSound1847_e_oai := @OAI.MUB6.Certificate.MixedSourceBridge.rowSound1847_e_oai
