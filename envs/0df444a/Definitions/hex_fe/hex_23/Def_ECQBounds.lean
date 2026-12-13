-- Prove2me | Definitions.hex_fe.hex_23.Def_ECQBounds
-- name    : ECQBounds
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:43:35.056352+00:00
-- url     : https://prove2.me/theorems/fe231c42-1e5a-55e5-a418-c31ebc1605ae
-- title:
--   Conditional entropy bounds and classical registers
-- statement:
--   Purification and strong subadditivity bound conditional entropy below by minus the entropy of the discarded system. The upper bound follows from nonnegative mutual information. The classical-register identities relate the Holevo quantity to the mutual information of a classical–quantum state and describe the action of a local channel.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include QIT.States.Purification.Gram, QIT.States.Purification.Canonical, QIT.Information.Entropy.Entropy, QIT.Information.AlickiFannesWinter, QIT.Classical.CQState. Adapted from QuAIR, Lean-QIT, revision c1d59b133b56e3d79efb11ee46a728d290f761f5 (Apache-2.0).

import Definitions.hex_1e.hex_83.Def_DVQuantum
import Mathlib.Tactic

/- QIT.States.Purification.Gram -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace QIT
universe u v w
noncomputable section
variable {a : Type u} [Fintype a] [DecidableEq a]
namespace PureVector

variable {r : Type u} {a : Type v}
variable [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a]

/-- View a bipartite pure vector as a target-by-reference amplitude matrix.

The entry `Ψ.amplitudeMatrix x i` is the amplitude of reference basis vector
`i` and target basis vector `x`.  With the local `rankOneMatrix` convention,
the target marginal is `Ψ.amplitudeMatrix * Ψ.amplitudeMatrixᴴ`. -/
def amplitudeMatrix (Ψ : PureVector (Prod r a)) : Matrix a r Complex :=
  fun x i => Ψ.amp (i, x)

@[simp]
theorem amplitudeMatrix_apply (Ψ : PureVector (Prod r a)) (x : a) (i : r) :
    Ψ.amplitudeMatrix x i = Ψ.amp (i, x) :=
  rfl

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
end State
end
end QIT
end

/- QIT.Information.Entropy.Entropy -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace QIT
universe u v w
noncomputable section
variable {a : Type u} [Fintype a] [DecidableEq a]
namespace State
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
    Matrix.roots_re_xlog2_sum_eq_of_X_pow_mul_eq
      (P := Ψ.state.marginalA.matrix.charpoly)
      (Q := Ψ.state.marginalB.matrix.charpoly)
      hP hQ hchar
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
    simp [Φ, State.marginalB, punitProdEquiv, QIT.partialTraceA]
    rfl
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
    exact τ.canonicalPurification_matrix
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
  exact hzero ▸ hDPI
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

/- QIT.Classical.CQState -/
section
open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace Ensemble
/-- Tracing out the quantum system gives the classical distribution diag(p). -/
theorem partialTraceB_cqState (E : Ensemble ι a) :
    partialTraceB (E.cqState.matrix) = Matrix.diagonal (fun x => ((E.probs x : ℂ))) := by
  ext x x'
  simp only [cqState_matrix, partialTraceB, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  by_cases h : x = x'
  · subst h
    rw [if_pos rfl]
    have key : ∀ (i : a),
        (∑ c : ι, (E.probs c • (Matrix.single c c (1 : ℂ) x x * (E.states c).matrix i i) : ℂ)) =
          (E.probs x • (E.states x).matrix i i : ℂ) := by
      intro i
      rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
          fun c _ hc => by
            have hz : Matrix.single c c (1 : ℂ) x x = 0 := by
              rw [Matrix.single_apply, if_neg fun hcc => hc hcc.1]
            rw [hz, zero_mul, smul_zero]]
      simp only [Matrix.single_apply, and_self_iff, if_true, one_mul]
    simp only [key]
    rw [← Finset.smul_sum]
    show (E.probs x) • ((E.states x).matrix.trace) = ↑↑(E.probs x)
    rw [(E.states x).trace_eq_one, Algebra.smul_def, mul_one]
    rfl
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : Matrix.single j j (1 : ℂ) x x' = 0 := by
      rw [Matrix.single_apply, if_neg fun hcc => h (hcc.1.symm.trans hcc.2)]
    rw [hz, zero_mul, smul_zero]

end Ensemble
end
end QIT
end

/- QIT.Information.Entropy.EntropyTensorPower -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace QIT
universe u v w
noncomputable section
variable {a : Type u} [Fintype a] [DecidableEq a]
namespace State
lemma vonNeumann_eq_neg_sum_xlog2_of_diagonal
    (ρ : State a) (p : a → ℝ)
    (hρ : ρ.matrix = Matrix.diagonal fun i => (p i : ℂ)) :
    vonNeumann ρ = -(∑ i, xlog2 (p i)) := by
  have hD : (Matrix.diagonal fun i => (p i : ℂ)).IsHermitian := hρ ▸ ρ.pos.isHermitian
  have hSpec : eigenvalueMultiset ρ.pos.isHermitian = Multiset.map p Finset.univ.val := by
    rw [eigenvalueMultiset_eq_of_eq hρ ρ.pos.isHermitian hD,
      eigenvalueMultiset_diagonal_ofReal p hD]
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset, hSpec]
  simp only [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl
end State
/-- The classical-register marginal of a cq state has Shannon entropy:
`S(ω_X) = -Σ_x xlog₂ p_x` (the base-2 Shannon entropy of the ensemble's
distribution). -/
theorem cqState_marginalA_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState.marginalA = -(∑ x, xlog2 ((E.probs x : ℝ))) := by
  have hρ : E.cqState.marginalA.matrix =
      Matrix.diagonal fun x => ((E.probs x : ℝ) : ℂ) := by
    rw [State.marginalA_matrix, Ensemble.partialTraceB_cqState]
  rw [State.vonNeumann_eq_neg_sum_xlog2_of_diagonal E.cqState.marginalA
      (fun x => (E.probs x : ℝ)) hρ]
end
end QIT
end

/- QIT.Information.CQChannel -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace QIT
universe u v w
noncomputable section
variable {a : Type u} [Fintype a] [DecidableEq a]
/-- Applying a right-local channel to a cq state applies the channel to each
quantum block. -/
theorem applyState_id_prod_cqState_matrix
    {ι : Type u} {c : Type v} {d : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d]
    (E : Ensemble ι c) (D : Channel c d) :
    (((Channel.idChannel ι).prod D).applyState E.cqState).matrix =
      ∑ i : ι, (E.probs i : ℂ) •
        Matrix.kronecker (Matrix.single i i (1 : ℂ)) (D.applyState (E.states i)).matrix := by
  change MatrixMap.kron (Channel.idChannel ι).map D.map E.cqState.matrix = _
  rw [Ensemble.cqState_matrix]
  change MatrixMap.kron (Channel.idChannel ι).map D.map
      (∑ i : ι, (E.probs i : ℂ) •
        Matrix.kronecker (Matrix.single i i (1 : ℂ)) (E.states i).matrix) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul, MatrixMap.kron_apply_kronecker]
  simp [Channel.applyState, Channel.idChannel, MatrixMap.ofKraus]
end
end QIT
end


