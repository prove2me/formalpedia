-- Prove2me | Definitions.hex_7b.hex_cc.Def_QPCEntropy
-- name    : QPCEntropy
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:36:14.55357+00:00
-- url     : https://prove2.me/theorems/7bccfcc9-3c9d-5174-90ef-49cd700e9143
-- title:
--   Purification and bounds on conditional entropy
-- statement:
--   Canonical purification relates the spectra of complementary reduced states. Subadditivity and the entropy bound in terms of dimension give upper and lower bounds on conditional entropy. They control the contribution of a transmitted register in the channel construction.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include QIT.Util.Matrix, QIT.States.Purification.Gram, QIT.States.Purification.Canonical, QIT.Information.Entropy.Entropy, QIT.Information.AlickiFannesWinter. Adapted from QuAIR, Lean-QIT, revision c1d59b133b56e3d79efb11ee46a728d290f761f5 (Apache-2.0).

import Definitions.hex_c2.hex_7a.Def_ECBase03
import Definitions.hex_6f.hex_e7.Def_ECBase05
import Definitions.hex_1e.hex_83.Def_DVQuantum
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/- QIT.Util.Matrix -/
section
/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

variable {a : Type u} {b : Type v}

/-- `Tr_A` is additive. -/
theorem partialTraceA_add [Fintype a] (X Y : CMatrix (Prod a b)) :
    partialTraceA (X + Y) = partialTraceA X + partialTraceA Y := by
  ext j j'; simp [partialTraceA, Finset.sum_add_distrib]

/-- `Tr_B` is additive. -/
theorem partialTraceB_add [Fintype b] (X Y : CMatrix (Prod a b)) :
    partialTraceB (X + Y) = partialTraceB X + partialTraceB Y := by
  ext i i'; simp [partialTraceB, Finset.sum_add_distrib]
end
end QIT
end

/- QIT.States.Purification.Gram -/
section
/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

open scoped ComplexOrder MatrixOrder
open Matrix

namespace QIT

universe u v w

noncomputable section

namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

/-- View a bipartite pure vector as a target-by-reference amplitude matrix.

The entry `Ψ.amplitudeMatrix x i` is the amplitude of reference basis vector
`i` and target basis vector `x`.  With the local `rankOneMatrix` convention,
the target marginal is `Ψ.amplitudeMatrix * Ψ.amplitudeMatrixᴴ`. -/
def amplitudeMatrix (Ψ : PureVector (Prod r a)) : Matrix a r Complex :=
  fun x i => Ψ.amp (i, x)

/-- Tracing out the reference factor of a rank-one pure state gives the
target-side amplitude Gram matrix. -/
theorem partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose
    (Ψ : PureVector (Prod r a)) :
    partialTraceA (a := r) (b := a) (rankOneMatrix Ψ.amp) =
      Ψ.amplitudeMatrix * Matrix.conjTranspose Ψ.amplitudeMatrix := by
  ext x y
  simp [partialTraceA, rankOneMatrix_apply, amplitudeMatrix, Matrix.mul_apply]
end PureVector
end
end QIT
end

/- QIT.States.Purification.Canonical -/
section
/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

namespace State

/-- The canonical purification amplitude: the maximally-entangled reshape
`ψ(i,j) = (√ρ)_{j i}`, with reference index `i` and target index `j`. -/
def canonicalPurificationAmp (ρ : State a) : Prod a a → ℂ :=
  fun (i, j) => ρ.sqrtMatrix j i

/-- The rank-one kernel of the canonical amplitude traces back to the state:
`partialTraceA (rankOneMatrix ψ) = ρ.matrix`. -/
theorem canonicalPurification_matrix (ρ : State a) :
    partialTraceA (rankOneMatrix ρ.canonicalPurificationAmp) = ρ.matrix := by
  ext j j'
  simp only [partialTraceA, rankOneMatrix_apply, State.canonicalPurificationAmp]
  rw [← ρ.sqrtMatrix_mul_self, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ρ.sqrtMatrix_isHermitian.apply i j']

/-- The canonical purification of `ρ`, as a pure vector on `Prod a a`. -/
def canonicalPurification (ρ : State a) : PureVector (Prod a a) where
  amp := ρ.canonicalPurificationAmp
  trace_rankOne_eq_one := by
    rw [← partialTraceA_trace (rankOneMatrix ρ.canonicalPurificationAmp),
        canonicalPurification_matrix]
    exact ρ.trace_eq_one

/-- The canonical purification purifies `ρ`. -/
theorem canonicalPurification_purifies (ρ : State a) :
    ρ.canonicalPurification.Purifies ρ := by
  rw [PureVector.purifies_iff, PureVector.state_matrix]
  exact canonicalPurification_matrix ρ
end State
end
end QIT
end

/- QIT.Information.Entropy.Entropy -/
section
/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

section Log2OrderTransport

open Set

end Log2OrderTransport

namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]

variable {c : Type w} [Fintype c] [DecidableEq c]

private theorem roots_X_pow_map_re_xlog2_sum_zero (n : ℕ) :
    ((Polynomial.X ^ n : Polynomial ℂ).roots.map fun z : ℂ => xlog2 z.re).sum = 0 := by
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton]
  simp [xlog2]

private theorem roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    {P Q : Polynomial ℂ} (m n : ℕ) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : Polynomial.X ^ m * P = Polynomial.X ^ n * Q) :
    (P.roots.map fun z : ℂ => xlog2 z.re).sum =
      (Q.roots.map fun z : ℂ => xlog2 z.re).sum := by
  have hXm : (Polynomial.X ^ m : Polynomial ℂ) ≠ 0 := by simp
  have hXn : (Polynomial.X ^ n : Polynomial ℂ) ≠ 0 := by simp
  have hleft_ne : (Polynomial.X ^ m : Polynomial ℂ) * P ≠ 0 := mul_ne_zero hXm hP
  have hright_ne : (Polynomial.X ^ n : Polynomial ℂ) * Q ≠ 0 := mul_ne_zero hXn hQ
  have hroots := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul hleft_ne, Polynomial.roots_mul hright_ne] at hroots
  have hsum :=
    congrArg (fun s : Multiset ℂ => (s.map fun z : ℂ => xlog2 z.re).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add] at hsum
  rw [roots_X_pow_map_re_xlog2_sum_zero m,
    roots_X_pow_map_re_xlog2_sum_zero n] at hsum
  simpa using hsum

private theorem pureVector_marginalA_matrix_eq_conjTranspose_mul_amplitudeMatrix
    {r : Type u} {α : Type v} [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (Ψ : PureVector (Prod r α)) :
    Ψ.state.marginalA.matrix =
      Matrix.transpose Ψ.amplitudeMatrix *
        Matrix.conjTranspose (Matrix.transpose Ψ.amplitudeMatrix) := by
  ext i j
  simp [PureVector.amplitudeMatrix, State.marginalA, QIT.partialTraceB,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    PureVector.state_matrix, rankOneMatrix_apply]

/-- Complementary marginals of a finite-dimensional pure bipartite state have
the same von Neumann entropy. -/
theorem pureVector_marginalA_vonNeumann_eq_marginalB
    {r : Type u} {α : Type v} [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
    (Ψ : PureVector (Prod r α)) :
    Ψ.state.marginalA.vonNeumann = Ψ.state.marginalB.vonNeumann := by
  let A : Matrix α r ℂ := Ψ.amplitudeMatrix
  let AT : Matrix r α ℂ := Matrix.transpose A
  have hA :
      Ψ.state.marginalA.matrix = AT * Matrix.conjTranspose AT := by
    simpa [A, AT] using pureVector_marginalA_matrix_eq_conjTranspose_mul_amplitudeMatrix Ψ
  have hB :
      Ψ.state.marginalB.matrix = A * Matrix.conjTranspose A := by
    rw [State.marginalB_matrix, PureVector.state_matrix]
    simpa [A] using
      PureVector.partialTraceA_rankOneMatrix_eq_amplitudeMatrix_mul_conjTranspose Ψ
  have hright_matrix :
      Matrix.conjTranspose AT * AT =
        Matrix.transpose (A * Matrix.conjTranspose A) := by
    ext i j
    simp [A, AT, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      mul_comm]
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset,
    vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  have hchar :
      Polynomial.X ^ Fintype.card α * Ψ.state.marginalA.matrix.charpoly =
        Polynomial.X ^ Fintype.card r * Ψ.state.marginalB.matrix.charpoly := by
    rw [hA, hB]
    have hcomm :=
      Matrix.charpoly_mul_comm' (A := AT) (B := Matrix.conjTranspose AT)
    rw [hright_matrix, Matrix.charpoly_transpose] at hcomm
    simpa [A, AT, Matrix.mul_assoc] using hcomm
  have hP : Ψ.state.marginalA.matrix.charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hQ : Ψ.state.marginalB.matrix.charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hroot :=
    roots_re_xlog2_sum_eq_of_X_pow_mul_eq
      (P := Ψ.state.marginalA.matrix.charpoly)
      (Q := Ψ.state.marginalB.matrix.charpoly)
      (Fintype.card α) (Fintype.card r) hP hQ hchar
  have hrootsA := Ψ.state.marginalA.pos.isHermitian.roots_charpoly_eq_eigenvalues
  have hrootsB := Ψ.state.marginalB.pos.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hrootsA, hrootsB] at hroot
  simpa [eigenvalueMultiset, Multiset.map_map, Function.comp_def] using hroot
end State
end
end QIT
end

/- QIT.Information.AlickiFannesWinter -/
section
/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

namespace QIT

open Filter
open scoped ComplexOrder MatrixOrder NNReal

universe u v

noncomputable section

namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]
variable {b : Type v} [Fintype b] [DecidableEq b]

private def punitProdEquiv (α : Type v) : α ≃ Prod PUnit.{1} α where
  toFun x := (PUnit.unit, x)
  invFun x := x.2
  left_inv := by intro x; rfl
  right_inv := by rintro ⟨⟨⟩, x⟩; rfl

/-- The von Neumann entropy of a finite-dimensional pure state is zero. -/
theorem pureVector_vonNeumann_eq_zero
    {α : Type v} [Fintype α] [DecidableEq α] (Ψ : PureVector α) :
    Ψ.state.vonNeumann = 0 := by
  let Φ : PureVector (Prod PUnit.{1} α) := Ψ.reindex (punitProdEquiv α)
  have hmargA : Φ.state.marginalA.vonNeumann = 0 :=
    vonNeumann_punit_eq_zero Φ.state.marginalA
  have hmargB : Φ.state.marginalB = Ψ.state := by
    apply State.ext
    ext i j
    simp [Φ, State.marginalB, punitProdEquiv, QIT.partialTraceA, PureVector.reindex]
  have hdual := pureVector_marginalA_vonNeumann_eq_marginalB Φ
  rw [hmargA, hmargB] at hdual
  exact hdual.symm

private def assocLeftEquiv (a : Type u) (b : Type v) (c : Type*) :
    Prod (Prod a b) c ≃ Prod a (Prod b c) where
  toFun x := (x.1.1, (x.1.2, x.2))
  invFun x := ((x.1, x.2.1), x.2.2)
  left_inv := by rintro ⟨⟨x, y⟩, z⟩; rfl
  right_inv := by rintro ⟨x, y, z⟩; rfl

private theorem pureVector_marginalBC_vonNeumann_eq_marginalA
    {c : Type*} [Fintype c] [DecidableEq c]
    (Ψ : PureVector (Prod (Prod a b) c)) :
    Ψ.state.marginalBC.vonNeumann = Ψ.state.marginalA.marginalA.vonNeumann := by
  let Φ : PureVector (Prod a (Prod b c)) := Ψ.reindex (assocLeftEquiv a b c)
  have hA : Φ.state.marginalA = Ψ.state.marginalA.marginalA := by
    apply State.ext
    ext i j
    simp [Φ, assocLeftEquiv, PureVector.reindex_state, State.reindex,
      State.marginalA, QIT.partialTraceB, Fintype.sum_prod_type]
  have hB : Φ.state.marginalB = Ψ.state.marginalBC := by
    apply State.ext
    ext i j
    simp [Φ, assocLeftEquiv, PureVector.reindex_state, State.reindex,
      State.marginalB, State.marginalBC, QIT.partialTraceA]
  have hdual := pureVector_marginalA_vonNeumann_eq_marginalB Φ
  rw [hA, hB] at hdual
  exact hdual.symm

/-- Araki--Lieb half-inequality in conditional-entropy form:
`H(A|B)_τ ≥ -H(A)_τ`, equivalently `H(AB)_τ ≥ H(B)_τ - H(A)_τ`. -/
theorem conditionalEntropy_neg_marginalA_le (τ : State (Prod a b)) :
    -τ.marginalA.vonNeumann ≤ τ.conditionalEntropy := by
  let Ψ₀ : PureVector (Prod (Prod a b) (Prod a b)) :=
    τ.canonicalPurification.reindex (Equiv.prodComm (Prod a b) (Prod a b))
  have hAB : Ψ₀.state.marginalA = τ := by
    apply State.ext
    have hswap : ∀ X : CMatrix (Prod (Prod a b) (Prod a b)),
        partialTraceB (X.submatrix Prod.swap Prod.swap) = partialTraceA X := by
      intro X
      ext ab ab'
      simp [partialTraceA, partialTraceB, Matrix.submatrix_apply, Prod.swap_prod_mk]
    rw [show Ψ₀.state.marginalA.matrix =
        partialTraceB
          ((rankOneMatrix τ.canonicalPurification.amp).submatrix Prod.swap Prod.swap) from by
      simp [Ψ₀, State.marginalA, PureVector.reindex_state, State.reindex,
        PureVector.state_matrix]]
    rw [hswap]
    exact τ.canonicalPurification_purifies
  have hB : Ψ₀.state.marginalBOfABC = τ.marginalB := by
    rw [State.marginalBOfABC_eq, State.marginalAB_eq_marginalA, hAB]
  have hA : Ψ₀.state.marginalA.marginalA = τ.marginalA := by
    rw [hAB]
  have hwhole : Ψ₀.state.vonNeumann = 0 := pureVector_vonNeumann_eq_zero Ψ₀
  have hBC :
      Ψ₀.state.marginalBC.vonNeumann = τ.marginalA.vonNeumann := by
    rw [pureVector_marginalBC_vonNeumann_eq_marginalA Ψ₀, hA]
  have hssa := State.condMutualInfo_nonneg (ρ := Ψ₀.state)
  rw [State.condMutualInfo_eq, State.marginalAB_eq_marginalA, hAB, hB, hBC, hwhole] at hssa
  rw [conditionalEntropy_eq]
  linarith

theorem mutualInformation_nonneg (ρ : State (Prod a b)) :
    0 ≤ QIT.mutualInformation ρ := by
  have hDPI :=
    QIT.mutualInformation_dataProcessing_local_channels_ge ρ
      (terminalMeasureChannel a) (terminalMeasureChannel b)
  have hzero :
      QIT.mutualInformation
          (((terminalMeasureChannel a).prod (terminalMeasureChannel b)).applyState ρ) = 0 :=
    mutualInformation_punit_punit_eq_zero _
  linarith

/-- Conditional entropy is bounded above by the logarithm of the left
system dimension. -/
theorem conditionalEntropy_le_log_card_left (τ : State (Prod a b)) :
    τ.conditionalEntropy ≤ log2 (Fintype.card a) := by
  have hI : 0 ≤ QIT.mutualInformation τ := mutualInformation_nonneg τ
  have hA : τ.marginalA.vonNeumann ≤ log2 (Fintype.card a) :=
    vonNeumann_le_log_card τ.marginalA
  rw [QIT.mutualInformation] at hI
  rw [conditionalEntropy_eq]
  linarith

/-- Conditional entropy is bounded below by minus the logarithm of the left
system dimension.  This is the lower half of the finite-dimensional
dimension sandwich used at the end of Winter's AFW proof. -/
theorem conditionalEntropy_neg_log_card_left_le (τ : State (Prod a b)) :
    -log2 (Fintype.card a) ≤ τ.conditionalEntropy := by
  have hAraki : -τ.marginalA.vonNeumann ≤ τ.conditionalEntropy :=
    conditionalEntropy_neg_marginalA_le τ
  have hA : τ.marginalA.vonNeumann ≤ log2 (Fintype.card a) :=
    vonNeumann_le_log_card τ.marginalA
  linarith
end State
end
end QIT
end


