-- Prove2me | Definitions.hex_f6.hex_cc.Def_ECBase01
-- name    : ECBase01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:00.012+00:00
-- url     : https://prove2.me/theorems/f6ccdf6b-e4a5-5b6c-b3b3-19d3e389fc56
-- title:
--   Finite quantum channels and entropy
-- statement:
--   A finite quantum state $\rho$ is a positive semidefinite complex matrix of trace one. Its entropy $S(\rho)$ is the Shannon entropy of its eigenvalues, in nats. For a finite ensemble of states $\rho_i$ with probabilities $p_i$ and average $\bar\rho=\sum_i p_i\rho_i$, the bounds are
--   $$
--   0\le S(\bar\rho)-\sum_i p_i S(\rho_i)\le -\sum_i p_i\ln p_i.
--   $$
--   The Holevo quantity of a channel is the supremum of the middle expression over its output ensembles. Channels are given by Kraus operators. Entropy adds on tensor products, and a channel and its complementary channel have equal output entropy on every pure input.
-- source:
--   Jinzhao Wang, Classical capacity of quantum channels is extensively superadditive, Lean sources at https://github.com/JWang226/Holevo-Additivity-Gap/tree/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity. Adapted for Lean 4.33.1 from Entropy, StateEnsembles, Channels, EntropyProducts, EntropyMixtures, PureChannelEntropy.

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

section

/- Nonadditivity.Entropy -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Entropy and purity components of `nonadditivity.tex`

The results in the first sections are unconditional statements about finite
probability distributions and complex positive semidefinite matrices. Entropies
use natural logarithms. Divide by `Real.log 2` to obtain the paper's convention.

The Bell weight computation proves the Shannon entropy of the actual list of
weights. It does not claim to prove the quantum mixture entropy inequality,
the complementary-output entropy identity, or the Weyl extension theorem.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

def shannon {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

def distributionPurity {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, p i ^ 2

theorem distributionPurity_pos {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hsum : ∑ i, p i = 1) : 0 < distributionPurity p := by
  classical
  have hn : 0 ≤ distributionPurity p := Finset.sum_nonneg (fun i _ => sq_nonneg (p i))
  by_contra hp
  have hz : distributionPurity p = 0 := le_antisymm (le_of_not_gt hp) hn
  have hzero : ∀ i, p i = 0 := by
    intro i
    have hi : p i ^ 2 ≤ distributionPurity p := Finset.single_le_sum
      (fun j _ => sq_nonneg (p j)) (Finset.mem_univ i)
    nlinarith
  simp only [hzero, Finset.sum_const_zero] at hsum
  norm_num at hsum

/-- The order-two Rényi lower bound for a finite distribution, including zero weights. -/
theorem shannon_ge_neg_log_purity {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    -Real.log (distributionPurity p) ≤ shannon p := by
  classical
  let r := distributionPurity p
  have hr : 0 < r := distributionPurity_pos p hsum
  have hterm (i : ι) :
      p i * (Real.log (p i) - Real.log r) ≤ p i * (p i / r - 1) := by
    by_cases hz : p i = 0
    · simp [hz]
    · have hi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
      have hh := Real.log_le_sub_one_of_pos (div_pos hi hr)
      rw [Real.log_div hz (ne_of_gt hr)] at hh
      exact mul_le_mul_of_nonneg_left hh (hp i)
  have hsumterm := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hleft : (∑ i, p i * (Real.log (p i) - Real.log r)) =
      (∑ i, p i * Real.log (p i)) - Real.log r := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hright : (∑ i, p i * (p i / r - 1)) = 0 := by
    simp only [mul_sub, mul_one, ← mul_div_assoc, ← pow_two,
      Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
    change r / r - 1 = 0
    simp [ne_of_gt hr]
  rw [hleft, hright] at hsumterm
  unfold shannon
  change -Real.log r ≤ _
  linarith

theorem shannon_nonneg {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) : 0 ≤ shannon p := by
  classical
  have hterm (i : ι) : p i * Real.log (p i) ≤ 0 := by
    by_cases hz : p i = 0
    · simp [hz]
    · have hi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
      have hle : p i ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      exact mul_nonpos_of_nonneg_of_nonpos (hp i) (Real.log_nonpos (le_of_lt hi) hle)
  have hsumterm := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hterm i)
  unfold shannon
  linarith

/-- The usual finite-alphabet entropy maximum, proved directly from `log x ≤ x-1`. -/
theorem shannon_le_log_card {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    shannon p ≤ Real.log (Fintype.card ι) := by
  classical
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    change (0 : ℝ) < Fintype.card ι
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hterm (i : ι) : p i - 1 / d - p i * Real.log d ≤ p i * Real.log (p i) := by
    by_cases hz : p i = 0
    · simp only [hz, zero_sub, zero_mul, sub_zero]
      exact neg_nonpos.mpr (le_of_lt (div_pos zero_lt_one hd))
    · have hi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
      have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos hd hi)
      rw [Real.log_mul (ne_of_gt hd) hz] at hlog
      have hm := mul_le_mul_of_nonneg_left hlog (hp i)
      have hfrac : p i * (1 - (d * p i)⁻¹) = p i - 1 / d := by
        field_simp
      rw [hfrac] at hm
      nlinarith
  have hsumterm := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hleft : (∑ i, (p i - 1 / d - p i * Real.log d)) = -Real.log d := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, one_mul]
    change 1 - d * (1 / d) - Real.log d = -Real.log d
    field_simp
    ring
  rw [hleft] at hsumterm
  unfold shannon
  change _ ≤ Real.log d
  linarith

/-- The scalar cancellation used in the adjoint-bound-to-purity argument.
The hypothesis is explicit: this theorem does not supply the channel adjoint
duality or the operator-norm expectation estimate. -/
theorem norm_le_of_sq_le_mul {E : Type*} [SeminormedAddCommGroup E]
    (X : E) (t : ℝ) (ht : 0 ≤ t) (h : ‖X‖ ^ 2 ≤ t * ‖X‖) : ‖X‖ ≤ t := by
  by_cases hz : ‖X‖ = 0
  · simpa [hz] using ht
  · have hp : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hz)
    nlinarith

/-! ## Actual finite quantum density matrices -/

/-- A finite-dimensional quantum density matrix. -/
structure DensityMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] where
  matrix : Matrix ι ι ℂ
  positive : matrix.PosSemidef
  normalized : matrix.trace = 1

def DensityMatrix.weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : ι → ℝ :=
  ρ.positive.isHermitian.eigenvalues

theorem DensityMatrix.weights_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (i : ι) : 0 ≤ ρ.weights i :=
  ρ.positive.eigenvalues_nonneg i

theorem DensityMatrix.weights_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : ∑ i, ρ.weights i = 1 := by
  have h := ρ.positive.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.normalized] at h
  have hre := congrArg Complex.re h
  simpa [DensityMatrix.weights] using hre.symm

/-- Von Neumann entropy defined spectrally, with the convention `0 log 0 = 0`. -/
def DensityMatrix.vonNeumann {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : ℝ := shannon ρ.weights

/-- Spectral purity. The following theorem identifies it with the matrix trace. -/
def DensityMatrix.purity {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : DensityMatrix ι) : ℝ := distributionPurity ρ.weights

theorem DensityMatrix.purity_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : 0 < ρ.purity :=
  distributionPurity_pos ρ.weights ρ.weights_sum

theorem DensityMatrix.trace_square_eq_purity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : (ρ.matrix * ρ.matrix).trace = (ρ.purity : ℂ) := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (ρ.weights i : ℂ))
  have hs : ρ.matrix = Unitary.conjStarAlgAut ℂ _ U D :=
    ρ.positive.isHermitian.spectral_theorem
  calc
    (ρ.matrix * ρ.matrix).trace =
        (Unitary.conjStarAlgAut ℂ _ U (D * D)).trace := by rw [map_mul, ← hs]
    _ = (D * D).trace := by
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
        Unitary.coe_star_mul_self, Matrix.one_mul]
    _ = (ρ.purity : ℂ) := by
      simp [D, DensityMatrix.purity, distributionPurity, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal, pow_two]

/-- The actual von Neumann entropy versus order-two Rényi entropy inequality. -/
theorem DensityMatrix.vonNeumann_ge_neg_log_purity
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) :
    -Real.log ρ.purity ≤ ρ.vonNeumann :=
  shannon_ge_neg_log_purity ρ.weights ρ.weights_nonneg ρ.weights_sum

theorem DensityMatrix.vonNeumann_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) :
    0 ≤ ρ.vonNeumann :=
  shannon_nonneg ρ.weights ρ.weights_nonneg ρ.weights_sum

theorem DensityMatrix.vonNeumann_le_log_dim
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) :
    ρ.vonNeumann ≤ Real.log (Fintype.card ι) :=
  shannon_le_log_card ρ.weights ρ.weights_nonneg ρ.weights_sum

/-- Deviation from the maximally mixed output. -/
def DensityMatrix.centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : Matrix ι ι ℂ :=
  ρ.matrix - (1 / (Fintype.card ι : ℂ)) • 1

theorem DensityMatrix.centered_isHermitian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ρ : DensityMatrix ι) : ρ.centered.IsHermitian := by
  simp [Matrix.IsHermitian, DensityMatrix.centered,
    ρ.positive.isHermitian.eq]

theorem DensityMatrix.centered_trace_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) : ρ.centered.trace = 0 := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [DensityMatrix.centered, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, ρ.normalized, hd]

/-- Trace pairing with the output equals the squared centered Hilbert--Schmidt length. -/
theorem DensityMatrix.centered_trace_pairing {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) :
    (ρ.centered * ρ.centered).trace = (ρ.matrix * ρ.centered).trace := by
  change ((ρ.matrix - (1 / (Fintype.card ι : ℂ)) • 1) * ρ.centered).trace = _
  simp [Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_smul, ρ.centered_trace_zero]

/-- The exact centered-purity decomposition used in Lemma `purity`. -/
theorem DensityMatrix.centered_trace_square {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) :
    (ρ.centered * ρ.centered).trace =
      (ρ.purity : ℂ) - 1 / (Fintype.card ι : ℂ) := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [DensityMatrix.centered, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.trace_smul, ρ.normalized,
    Matrix.trace_one, ρ.trace_square_eq_purity, smul_eq_mul, mul_one]
  field_simp
  ring

theorem DensityMatrix.purity_eq_inv_dim_add_centered {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) :
    ρ.purity = 1 / (Fintype.card ι : ℝ) +
      (ρ.centered * ρ.centered).trace.re := by
  have h := congrArg Complex.re ρ.centered_trace_square
  simp only [Complex.sub_re, Complex.ofReal_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re] at h
  linarith

/-- A concrete entropy bound for a finite density matrix satisfying a purity certificate.
This is the final entropy step of Lemma `purity`, independent of how the
certificate is produced. -/
theorem DensityMatrix.entropy_bound_of_purity {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) (t : ℝ)
    (hpurity : ρ.purity ≤ 1 / (Fintype.card ι : ℝ) + t ^ 2) :
    Real.log (Fintype.card ι) - Real.log (1 + (Fintype.card ι : ℝ) * t ^ 2) ≤
      ρ.vonNeumann := by
  have hd : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos
  have hb : 0 < 1 / (Fintype.card ι : ℝ) + t ^ 2 :=
    add_pos_of_pos_of_nonneg (div_pos zero_lt_one hd) (sq_nonneg t)
  have hlog := Real.log_le_log ρ.purity_pos hpurity
  have hrearr : 1 / (Fintype.card ι : ℝ) + t ^ 2 =
      (1 + (Fintype.card ι : ℝ) * t ^ 2) / (Fintype.card ι : ℝ) := by
    field_simp
  have htpos : 0 < 1 + (Fintype.card ι : ℝ) * t ^ 2 := by
    nlinarith [mul_nonneg (le_of_lt hd) (sq_nonneg t)]
  rw [hrearr, Real.log_div (ne_of_gt htpos) (ne_of_gt hd)] at hlog
  have hrenyi := ρ.vonNeumann_ge_neg_log_purity
  linarith

/-- The centered Hilbert--Schmidt certificate implies both claims of Lemma `purity`. -/
theorem DensityMatrix.purity_and_entropy_of_centered_bound {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (ρ : DensityMatrix ι) (t : ℝ)
    (hcenter : (ρ.centered * ρ.centered).trace.re ≤ t ^ 2) :
    ρ.purity ≤ 1 / (Fintype.card ι : ℝ) + t ^ 2 ∧
    Real.log (Fintype.card ι) - Real.log (1 + (Fintype.card ι : ℝ) * t ^ 2) ≤
      ρ.vonNeumann := by
  have hp : ρ.purity ≤ 1 / (Fintype.card ι : ℝ) + t ^ 2 := by
    rw [ρ.purity_eq_inv_dim_add_centered]
    linarith
  exact ⟨hp, ρ.entropy_bound_of_purity t hp⟩

/-- Conjugation of a genuine density matrix by a genuine unitary matrix. -/
def DensityMatrix.unitaryConjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (U : unitary (Matrix ι ι ℂ)) : DensityMatrix ι where
  matrix := (U : Matrix ι ι ℂ) * ρ.matrix * (star U : Matrix ι ι ℂ)
  positive := ρ.positive.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  normalized := by
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
    exact ρ.normalized

theorem DensityMatrix.unitaryConjugate_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (U : unitary (Matrix ι ι ℂ)) :
    (ρ.unitaryConjugate U).weights = ρ.weights := by
  apply ((ρ.unitaryConjugate U).positive.isHermitian.eigenvalues_eq_eigenvalues_iff
    ρ.positive.isHermitian).mpr
  change (U * ρ.matrix * (star U : Matrix ι ι ℂ)).charpoly = ρ.matrix.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
    Matrix.one_mul]

/-- Unitary invariance of actual von Neumann entropy. -/
theorem DensityMatrix.unitaryConjugate_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (U : unitary (Matrix ι ι ℂ)) :
    (ρ.unitaryConjugate U).vonNeumann = ρ.vonNeumann := by
  simp only [DensityMatrix.vonNeumann, ρ.unitaryConjugate_weights U]

/-- Entrywise conjugation of a Hermitian density matrix equals its transpose. -/
def DensityMatrix.conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : DensityMatrix ι where
  matrix := ρ.matrix.transpose
  positive := ρ.positive.transpose
  normalized := by simpa using ρ.normalized

theorem DensityMatrix.conjugate_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : ρ.conjugate.weights = ρ.weights := by
  apply (ρ.conjugate.positive.isHermitian.eigenvalues_eq_eigenvalues_iff
    ρ.positive.isHermitian).mpr
  exact Matrix.charpoly_transpose ρ.matrix

/-- Entropy equality of conjugate quantum output states. -/
theorem DensityMatrix.conjugate_entropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) : ρ.conjugate.vonNeumann = ρ.vonNeumann := by
  simp only [DensityMatrix.vonNeumann, ρ.conjugate_weights]

/-! ## Bell-mixture weights (the classical component of Lemma `bell`) -/

def bellWeights (K : ℕ) : Option (Fin (K * (K - 1))) → ℝ
  | none => 1 / (K : ℝ)
  | some _ => 1 / (K : ℝ) ^ 2

theorem bellWeights_nonneg (K : ℕ) (i : Option (Fin (K * (K - 1)))) :
    0 ≤ bellWeights K i := by
  cases i <;> simp [bellWeights]

theorem bellWeights_sum (K : ℕ) (hK : 1 ≤ K) : ∑ i, bellWeights K i = 1 := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hm : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub hK]
    simp
  simp [Fintype.sum_option, bellWeights, hm]
  field_simp
  ring

/-- Exact Shannon entropy of one weight `1/K` and `K(K-1)` weights `1/K²`. -/
theorem bellWeights_shannon (K : ℕ) (hK : 1 ≤ K) :
    shannon (bellWeights K) = 2 * Real.log K - Real.log K / K := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hm : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub hK]
    simp
  simp [shannon, Fintype.sum_option, bellWeights, hm,
    Real.log_pow]
  field_simp
  ring

/-! ## The actual Bell-vector unitary identity -/

/-- The unnormalized Bell vector in the product basis. -/
def bellVector {ι : Type*} [DecidableEq ι] : ι × ι → ℂ :=
  fun ij => if ij.1 = ij.2 then 1 else 0

/-- `U ⊗ conjugate(U)` fixes the Bell vector, for any finite-dimensional unitary. -/
theorem unitary_kronecker_conjugate_fixes_bell {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) :
    ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map (starRingEnd ℂ)) *ᵥ
      (bellVector : ι × ι → ℂ) = bellVector := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.map_apply, bellVector, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

/-- The same identity for any scalar normalization, including `1 / sqrt(dim)`. -/
theorem unitary_kronecker_conjugate_fixes_scaled_bell
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (c : ℂ) :
    ((U : Matrix ι ι ℂ) ⊗ₖ (U : Matrix ι ι ℂ).map (starRingEnd ℂ)) *ᵥ
      (c • (bellVector : ι × ι → ℂ)) = c • bellVector := by
  rw [Matrix.mulVec_smul, unitary_kronecker_conjugate_fixes_bell]

end

end Nonadditivity.Entropy
end

section

/- Nonadditivity.StateEnsembles -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Ensembles of actual quantum states

Every average below is proved positive semidefinite and trace one. The
Holevo quantity is a supremum over normalized finite ensembles of states in
the specified output set. Entropies use natural logarithms.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[ext] theorem DensityMatrix.ext {ρ σ : DensityMatrix ι}
    (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

/-- A convex combination is an actual state, including zero-weight terms. -/
def DensityMatrix.mixture {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (ρ : κ → DensityMatrix ι) : DensityMatrix ι where
  matrix := ∑ k, (p k : ℂ) • (ρ k).matrix
  positive := Matrix.posSemidef_sum _ (fun k _ => (ρ k).positive.smul
    (show (0 : ℂ) ≤ (p k : ℂ) by exact_mod_cast hp k))
  normalized := by
    simp only [Matrix.trace_sum, Matrix.trace_smul, DensityMatrix.normalized]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum]
    simp

@[simp] theorem DensityMatrix.mixture_matrix {κ : Type*} [Fintype κ]
    (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (ρ : κ → DensityMatrix ι) :
    (DensityMatrix.mixture p hp hsum ρ).matrix = ∑ k, (p k : ℂ) • (ρ k).matrix := rfl

/-- The completely mixed state. -/
def maximallyMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    DensityMatrix ι where
  matrix := ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
  positive := Matrix.PosSemidef.one.smul (show (0 : ℂ) ≤ ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) by
    exact_mod_cast (show (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) by positivity))
  normalized := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp

theorem maximallyMixed_purity [Nonempty ι] :
    (maximallyMixed ι).purity = 1 / (Fintype.card ι : ℝ) := by
  have h := (maximallyMixed ι).trace_square_eq_purity
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hm : ((maximallyMixed ι).matrix * (maximallyMixed ι).matrix).trace =
      ((1 / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
    simp only [maximallyMixed, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.trace_smul, Matrix.trace_one, smul_smul]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_natCast]
    congr 1
    field_simp
  rw [hm] at h
  exact Complex.ofReal_injective h.symm

theorem maximallyMixed_entropy [Nonempty ι] :
    (maximallyMixed ι).vonNeumann = Real.log (Fintype.card ι) := by
  apply le_antisymm (maximallyMixed ι).vonNeumann_le_log_dim
  have h := (maximallyMixed ι).vonNeumann_ge_neg_log_purity
  simpa [maximallyMixed_purity, Real.log_inv] using h

end Nonadditivity.Entropy

namespace Nonadditivity.StateEnsembles

open Entropy
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Ensemble (outputs : Set (DensityMatrix ι)) where
  size : ℕ
  weight : Fin size → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  state : Fin size → DensityMatrix ι
  state_mem : ∀ i, state i ∈ outputs

def Ensemble.average {outputs : Set (DensityMatrix ι)} (e : Ensemble outputs) :
    DensityMatrix ι :=
  DensityMatrix.mixture e.weight e.weight_nonneg e.weight_sum e.state

def Ensemble.information {outputs : Set (DensityMatrix ι)} (e : Ensemble outputs) : ℝ :=
  e.average.vonNeumann - ∑ i, e.weight i * (e.state i).vonNeumann

def minimumEntropy (outputs : Set (DensityMatrix ι)) : ℝ :=
  sInf (DensityMatrix.vonNeumann '' outputs)

def quantity (outputs : Set (DensityMatrix ι)) : ℝ :=
  sSup (Set.range fun e : Ensemble outputs => e.information)

def singleton {outputs : Set (DensityMatrix ι)} (ρ : DensityMatrix ι)
    (hρ : ρ ∈ outputs) : Ensemble outputs where
  size := 1
  weight := fun _ => 1
  weight_nonneg := fun _ => zero_le_one
  weight_sum := by simp
  state := fun _ => ρ
  state_mem := fun _ => hρ

@[simp] theorem singleton_information {outputs : Set (DensityMatrix ι)}
    (ρ : DensityMatrix ι) (hρ : ρ ∈ outputs) :
    (singleton ρ hρ).information = 0 := by
  have ha : (singleton ρ hρ).average = ρ := by
    apply DensityMatrix.ext
    simp [Ensemble.average, singleton]
  unfold Ensemble.information
  rw [ha]
  change ρ.vonNeumann - (∑ _ : Fin 1, (1:ℝ) * ρ.vonNeumann) = 0
  simp

theorem entropy_bddBelow (outputs : Set (DensityMatrix ι)) :
    BddBelow (DensityMatrix.vonNeumann '' outputs) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ρ, _, rfl⟩
  exact ρ.vonNeumann_nonneg

theorem minimumEntropy_le {outputs : Set (DensityMatrix ι)}
    {ρ : DensityMatrix ι} (hρ : ρ ∈ outputs) :
    minimumEntropy outputs ≤ ρ.vonNeumann :=
  csInf_le (entropy_bddBelow outputs) ⟨ρ, hρ, rfl⟩

theorem information_le [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (e : Ensemble outputs) {s : ℝ}
    (hmin : ∀ ρ ∈ outputs, s ≤ ρ.vonNeumann) :
    e.information ≤ Real.log (Fintype.card ι) - s := by
  have hsum : s ≤ ∑ i, e.weight i * (e.state i).vonNeumann := by
    calc
      s = ∑ i, e.weight i * s := by rw [← Finset.sum_mul, e.weight_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hmin _ (e.state_mem i)) (e.weight_nonneg i)
  have hmax := e.average.vonNeumann_le_log_dim
  unfold Ensemble.information
  linarith

theorem information_bddAbove [Nonempty ι] (outputs : Set (DensityMatrix ι)) :
    BddAbove (Set.range fun e : Ensemble outputs => e.information) := by
  refine ⟨Real.log (Fintype.card ι), ?_⟩
  rintro _ ⟨e, rfl⟩
  simpa using information_le e (fun ρ _ => ρ.vonNeumann_nonneg)

theorem quantity_nonneg [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (hne : outputs.Nonempty) : 0 ≤ quantity outputs := by
  obtain ⟨ρ, hρ⟩ := hne
  have h := le_csSup (information_bddAbove outputs)
    (show (singleton ρ hρ).information ∈ Set.range (fun e : Ensemble outputs => e.information)
      from ⟨singleton ρ hρ, rfl⟩)
  simpa [quantity] using h

/-- The upper Holevo bound for a set of genuine quantum outputs. -/
theorem quantity_le [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (hne : outputs.Nonempty) {s : ℝ}
    (hmin : ∀ ρ ∈ outputs, s ≤ ρ.vonNeumann) :
    quantity outputs ≤ Real.log (Fintype.card ι) - s := by
  obtain ⟨ρ, hρ⟩ := hne
  unfold quantity
  have hs : (Set.range fun e : Ensemble outputs => e.information).Nonempty :=
    ⟨(singleton ρ hρ).information, singleton ρ hρ, rfl⟩
  apply csSup_le hs
  rintro _ ⟨e, rfl⟩
  exact information_le e hmin

theorem quantity_le_log_dim_sub_minimumEntropy [Nonempty ι]
    {outputs : Set (DensityMatrix ι)} (hne : outputs.Nonempty) :
    quantity outputs ≤ Real.log (Fintype.card ι) - minimumEntropy outputs :=
  quantity_le hne (fun _ hρ => minimumEntropy_le hρ)

/-- An orbit of *any* output gives a lower bound, without a minimizing state. -/
theorem orbit_lower_bound [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (e : Ensemble outputs) (ρ : DensityMatrix ι)
    (havg : e.average = maximallyMixed ι)
    (hent : ∀ i, (e.state i).vonNeumann = ρ.vonNeumann) :
    Real.log (Fintype.card ι) - ρ.vonNeumann ≤ quantity outputs := by
  have hinfo : e.information = Real.log (Fintype.card ι) - ρ.vonNeumann := by
    unfold Ensemble.information
    simp_rw [hent]
    rw [← Finset.sum_mul, e.weight_sum, one_mul, havg, maximallyMixed_entropy]
  rw [← hinfo]
  exact le_csSup (information_bddAbove outputs) ⟨e, rfl⟩

/-- Covariance suffices for the equality; compactness and attainment are unnecessary. -/
theorem quantity_eq_of_orbits [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (hne : outputs.Nonempty)
    (horbit : ∀ ρ ∈ outputs, ∃ e : Ensemble outputs,
      e.average = maximallyMixed ι ∧
      ∀ i, (e.state i).vonNeumann = ρ.vonNeumann) :
    quantity outputs = Real.log (Fintype.card ι) - minimumEntropy outputs := by
  apply le_antisymm (quantity_le_log_dim_sub_minimumEntropy hne)
  have hglb : Real.log (Fintype.card ι) - quantity outputs ≤ minimumEntropy outputs := by
    apply le_csInf (hne.image _)
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨e, havg, hent⟩ := horbit ρ hρ
    have h := orbit_lower_bound e ρ havg hent
    linarith
  linarith

end Nonadditivity.StateEnsembles
end
end

section

/- Nonadditivity.Channels -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}

/-- A finite Kraus realization of a completely positive trace-preserving map. -/
structure KrausChannel (ι ο κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype ο] [Fintype κ] where
  kraus : κ → Matrix ο ι ℂ
  complete : ∑ k, (kraus k).conjTranspose * kraus k = 1

namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]

/-- The Schrödinger map is the finite Kraus sum. -/
def map (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ) : Matrix ο ο ℂ :=
  ∑ k, T.kraus k * X * (T.kraus k).conjTranspose

@[simp] theorem map_add (T : KrausChannel ι ο κ) (X Y : Matrix ι ι ℂ) :
    T.map (X + Y) = T.map X + T.map Y := by
  simp [map, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

@[simp] theorem map_smul (T : KrausChannel ι ο κ) (c : ℂ) (X : Matrix ι ι ℂ) :
    T.map (c • X) = c • T.map X := by
  simp [map, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

@[simp] theorem map_zero (T : KrausChannel ι ο κ) : T.map 0 = 0 := by simp [map]

/-- The Kraus map as an actual complex linear map. -/
def linearMap (T : KrausChannel ι ο κ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ο ο ℂ where
  toFun := T.map
  map_add' := T.map_add
  map_smul' := T.map_smul

/-- Positivity is derived from the Kraus matrices by congruence. -/
theorem map_posSemidef (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ)
    (hX : X.PosSemidef) : (T.map X).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ (fun k _ =>
    hX.mul_mul_conjTranspose_same (T.kraus k))

/-- Trace preservation holds for every input matrix. -/
@[simp] theorem trace_map (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ) :
    (T.map X).trace = X.trace := by
  calc
    (T.map X).trace = ∑ k, (X * ((T.kraus k).conjTranspose * T.kraus k)).trace := by
      simp only [map, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    _ = (X * (∑ k, (T.kraus k).conjTranspose * T.kraus k)).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = X.trace := by rw [T.complete, Matrix.mul_one]

/-- Applying a concrete channel produces a concrete density matrix. -/
def output [DecidableEq ο] (T : KrausChannel ι ο κ) (ρ : DensityMatrix ι) :
    DensityMatrix ο where
  matrix := T.map ρ.matrix
  positive := T.map_posSemidef ρ.matrix ρ.positive
  normalized := (T.trace_map ρ.matrix).trans ρ.normalized

@[simp] theorem output_matrix [DecidableEq ο] (T : KrausChannel ι ο κ)
    (ρ : DensityMatrix ι) : (T.output ρ).matrix = T.map ρ.matrix := rfl

/-- A single identity Kraus operator. -/
def identity : KrausChannel ι ι Unit where
  kraus := fun _ => 1
  complete := by simp

@[simp] theorem identity_map (X : Matrix ι ι ℂ) :
    (identity : KrausChannel ι ι Unit).map X = X := by simp [identity, map]

/-- A single unitary Kraus operator. -/
def unitaryChannel (U : unitary (Matrix ι ι ℂ)) : KrausChannel ι ι Unit where
  kraus := fun _ => U
  complete := by simp [← Matrix.star_eq_conjTranspose]

@[simp] theorem unitaryChannel_map (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (unitaryChannel U).map X = (U : Matrix ι ι ℂ) * X * (U : Matrix ι ι ℂ).conjTranspose := by
  simp [unitaryChannel, map]

/-- The Hilbert–Schmidt adjoint channel on observables. -/
def adjointMap (T : KrausChannel ι ο κ) (Y : Matrix ο ο ℂ) : Matrix ι ι ℂ :=
  ∑ k, (T.kraus k).conjTranspose * Y * T.kraus k

@[simp] theorem adjointMap_add (T : KrausChannel ι ο κ) (X Y : Matrix ο ο ℂ) :
    T.adjointMap (X + Y) = T.adjointMap X + T.adjointMap Y := by
  simp [adjointMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

@[simp] theorem adjointMap_smul (T : KrausChannel ι ο κ) (c : ℂ) (X : Matrix ο ο ℂ) :
    T.adjointMap (c • X) = c • T.adjointMap X := by
  simp [adjointMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The adjoint on observables as an actual complex linear map. -/
def adjointLinearMap (T : KrausChannel ι ο κ) : Matrix ο ο ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := T.adjointMap
  map_add' := T.adjointMap_add
  map_smul' := T.adjointMap_smul

/-- The adjoint preserves Hermitian observables, including nonpositive ones. -/
theorem adjointMap_isHermitian (T : KrausChannel ι ο κ) (Y : Matrix ο ο ℂ)
    (hY : Y.IsHermitian) : (T.adjointMap Y).IsHermitian := by
  change Y.conjTranspose = Y at hY
  unfold Matrix.IsHermitian adjointMap
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hY, Matrix.mul_assoc]

/-- Positivity of the channel adjoint is also derived from its Kraus operators. -/
theorem adjointMap_posSemidef (T : KrausChannel ι ο κ) (Y : Matrix ο ο ℂ)
    (hY : Y.PosSemidef) : (T.adjointMap Y).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ (fun k _ =>
    hY.conjTranspose_mul_mul_same (T.kraus k))

@[simp] theorem adjointMap_one [DecidableEq ο] (T : KrausChannel ι ο κ) :
    T.adjointMap 1 = 1 := by simp [adjointMap, T.complete]

/-- The defining trace duality is proved directly, including rectangular Kraus operators. -/
theorem trace_duality (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ) (Y : Matrix ο ο ℂ) :
    (T.map X * Y).trace = (X * T.adjointMap Y).trace := by
  simp only [map, adjointMap, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    ((T.kraus k * X * (T.kraus k).conjTranspose) * Y).trace =
        (T.kraus k * (X * (T.kraus k).conjTranspose * Y)).trace := by
      simp only [Matrix.mul_assoc]
    _ = ((X * (T.kraus k).conjTranspose * Y) * T.kraus k).trace :=
      Matrix.trace_mul_comm _ _
    _ = (X * ((T.kraus k).conjTranspose * Y * T.kraus k)).trace := by
      simp only [Matrix.mul_assoc]

/-- A random unitary channel with any genuine probability distribution. -/
def randomUnitary (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (U : κ → unitary (Matrix ι ι ℂ)) : KrausChannel ι ι κ where
  kraus := fun k => (Real.sqrt (p k) : ℂ) • (U k : Matrix ι ι ℂ)
  complete := by
    have hTerm (k : κ) :
        ((Real.sqrt (p k) : ℂ) • (U k : Matrix ι ι ℂ)).conjTranspose *
          ((Real.sqrt (p k) : ℂ) • (U k : Matrix ι ι ℂ)) = (p k : ℂ) • (1 : Matrix ι ι ℂ) := by
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Matrix.star_eq_conjTranspose]
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
    simp_rw [hTerm]
    rw [← Finset.sum_smul]
    have hSum : ∑ k, (p k : ℂ) = 1 := by exact_mod_cast hsum
    rw [hSum, one_smul]

/-- The random-unitary channel's map is the advertised convex combination. -/
theorem randomUnitary_map (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) (U : κ → unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (randomUnitary p hp hsum U).map X =
      ∑ k, (p k : ℂ) • ((U k : Matrix ι ι ℂ) * X * (U k : Matrix ι ι ℂ).conjTranspose) := by
  simp only [map, randomUnitary]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]

/-- Uniform mixing of an arbitrary nonempty finite unitary family. -/
def uniformUnitary [Nonempty κ] (U : κ → unitary (Matrix ι ι ℂ)) :
    KrausChannel ι ι κ :=
  randomUnitary (fun _ => 1 / (Fintype.card κ : ℝ)) (fun _ => by positivity)
    (by simp [Fintype.card_ne_zero]) U

/-- The complementary channel swaps the output and environment coordinates
of the Stinespring Kraus tensor. -/
def complementary (T : KrausChannel ι ο κ) : KrausChannel ι κ ο where
  kraus := fun b => Matrix.of fun e a => T.kraus e b a
  complete := by
    ext i j
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) T.complete
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at h ⊢
    rw [Finset.sum_comm]
    exact h

/-- The environment output entries are the overlaps of the Kraus branches. -/
theorem complementary_map_entry (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ)
    (e f : κ) :
    (T.complementary.map X) e f =
      (T.kraus e * X * (T.kraus f).conjTranspose).trace := by
  simp only [map, complementary, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply]

/-- A trace-preserving isometric embedding, with one rectangular Kraus operator. -/
def isometryChannel (V : Matrix ο ι ℂ) (hV : V.conjTranspose * V = 1) :
    KrausChannel ι ο Unit where
  kraus := fun _ => V
  complete := by simpa using hV

/-- The actual Stinespring isometry, retaining both output and environment indices. -/
def stinespring (T : KrausChannel ι ο κ) : Matrix (ο × κ) ι ℂ :=
  fun z a => T.kraus z.2 z.1 a

/-- Kraus completeness proves the Stinespring matrix is isometric. -/
theorem stinespring_isometry (T : KrausChannel ι ο κ) :
    T.stinespring.conjTranspose * T.stinespring = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℂ => M i j) T.complete
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
  simp only [stinespring, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact h

/-- A genuine joint-output channel, before either subsystem is traced out. -/
def stinespringChannel (T : KrausChannel ι ο κ) : KrausChannel ι (ο × κ) Unit :=
  isometryChannel T.stinespring T.stinespring_isometry

@[simp] theorem stinespringChannel_map (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ) :
    T.stinespringChannel.map X = T.stinespring * X * T.stinespring.conjTranspose := by
  simp [stinespringChannel, isometryChannel, map]

/-- Tracing out the environment of the joint channel gives the original channel. -/
theorem stinespring_partialTrace_environment (T : KrausChannel ι ο κ)
    (X : Matrix ι ι ℂ) (b c : ο) :
    (∑ e, (T.stinespringChannel.map X) (b,e) (c,e)) = T.map X b c := by
  simp [stinespringChannel, isometryChannel, stinespring, map, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Tracing out the output of the same joint channel gives the complementary channel. -/
theorem stinespring_partialTrace_output (T : KrausChannel ι ο κ)
    (X : Matrix ι ι ℂ) (e f : κ) :
    (∑ b, (T.stinespringChannel.map X) (b,e) (b,f)) = T.complementary.map X e f := by
  simp [stinespringChannel, isometryChannel, stinespring, map, complementary,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

/-- Compose two channels by multiplying their Kraus operators. -/
def comp (S : KrausChannel ο μ η) (T : KrausChannel ι ο κ) :
    KrausChannel ι μ (κ × η) where
  kraus := fun z => S.kraus z.2 * T.kraus z.1
  complete := by
    simp only [Matrix.conjTranspose_mul, Fintype.sum_prod_type]
    calc
      (∑ k, ∑ l, (T.kraus k).conjTranspose * (S.kraus l).conjTranspose *
          (S.kraus l * T.kraus k)) =
          ∑ k, (T.kraus k).conjTranspose *
            (∑ l, (S.kraus l).conjTranspose * S.kraus l) * T.kraus k := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by simp [S.complete, T.complete]

omit [DecidableEq μ] in
theorem comp_map (S : KrausChannel ο μ η) (T : KrausChannel ι ο κ)
    (X : Matrix ι ι ℂ) : (S.comp T).map X = S.map (T.map X) := by
  simp only [map, comp, Matrix.conjTranspose_mul, Fintype.sum_prod_type,
    Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_assoc]

/-- Tensor channels use the Kronecker products of their Kraus operators. -/
def tensor (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) :
    KrausChannel (ι × μ) (ο × ν) (κ × η) where
  kraus := fun z => T.kraus z.1 ⊗ₖ S.kraus z.2
  complete := by
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Fintype.sum_prod_type]
    calc
      (∑ k, ∑ l, ((T.kraus k).conjTranspose * T.kraus k) ⊗ₖ
        ((S.kraus l).conjTranspose * S.kraus l)) =
          (∑ k, (T.kraus k).conjTranspose * T.kraus k) ⊗ₖ
            (∑ l, (S.kraus l).conjTranspose * S.kraus l) := by
        ext ⟨a,b⟩ ⟨c,d⟩
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = 1 := by rw [T.complete, S.complete, Matrix.one_kronecker_one]

omit [DecidableEq ο] in
/-- Tensor channels map product inputs to product outputs. -/
theorem tensor_map (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (X : Matrix ι ι ℂ) (Y : Matrix μ μ ℂ) :
    (T.tensor S).map (X ⊗ₖ Y) = T.map X ⊗ₖ S.map Y := by
  simp only [map, tensor, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Fintype.sum_prod_type]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- An arbitrary finite ancilla is the tensor product with the identity channel. -/
def amplify (T : KrausChannel ι ο κ) (a : Type*) [Fintype a] [DecidableEq a] :
    KrausChannel (a × ι) (a × ο) (Unit × κ) := identity.tensor T

omit [DecidableEq ο] in
/-- Complete positivity: every finite ancilla amplification preserves positivity. -/
theorem amplify_posSemidef (T : KrausChannel ι ο κ) (a : Type*)
    [Fintype a] [DecidableEq a] (X : Matrix (a × ι) (a × ι) ℂ)
    (hX : X.PosSemidef) : ((T.amplify a).map X).PosSemidef :=
  (T.amplify a).map_posSemidef X hX

/-- Complex conjugation of every Kraus operator. -/
def conjugate (T : KrausChannel ι ο κ) : KrausChannel ι ο κ where
  kraus := fun k => (T.kraus k).map star
  complete := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M.map star) T.complete
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.one_apply,
      Matrix.sum_apply, map_sum, mul_comm] using hij

omit [DecidableEq ο] in
/-- Conjugating both a channel and its input conjugates the output. -/
theorem conjugate_map (T : KrausChannel ι ο κ) (X : Matrix ι ι ℂ) :
    T.conjugate.map (X.map star) = (T.map X).map star := by
  ext i j
  simp [map, conjugate, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.sum_apply, map_sum, mul_comm]

end KrausChannel
end Operations

end Nonadditivity.Channels
end
end

section

/- Nonadditivity.EntropyProducts -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Tensor products of actual quantum density matrices

This file constructs the Kronecker product of two PSD trace-one complex
matrices and proves von Neumann entropy additivity. No entropy law or
eigenvalue formula is postulated: the proof uses unitary diagonalization,
characteristic-polynomial root multisets, and the logarithm product identity.
-/

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

theorem mul_log_mul (x y : ℝ) :
    (x * y) * Real.log (x * y) = (x * Real.log x) * y + x * (y * Real.log y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

/-- Shannon entropy is additive for product distributions, including zero weights. -/
theorem shannon_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    shannon (fun ij : ι × κ => p ij.1 * q ij.2) = shannon p + shannon q := by
  simp only [shannon, Fintype.sum_prod_type, mul_log_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hp, hq, mul_one, one_mul]
  ring

/-- The genuine tensor-product density matrix. -/
def DensityMatrix.tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    DensityMatrix (ι × κ) where
  matrix := ρ.matrix ⊗ₖ σ.matrix
  positive := ρ.positive.kronecker σ.positive
  normalized := by rw [Matrix.trace_kronecker, ρ.normalized, σ.normalized, one_mul]

theorem DensityMatrix.tensor_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    (ρ.tensor σ).matrix = ρ.matrix ⊗ₖ σ.matrix := rfl

/-- Tensoring actual unitaries gives an actual unitary. -/
def tensorUnitary {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (U : unitary (Matrix ι ι ℂ)) (V : unitary (Matrix κ κ ℂ)) :
    unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
  ⟨(U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change ((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ))ᴴ *
        ((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) = 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      simp only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]
      exact Matrix.one_kronecker_one (m := ι) (n := κ)
    · change ((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ)) *
        ((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ))ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      simp only [← Matrix.star_eq_conjTranspose]
      have hU : (U : Matrix ι ι ℂ) * star (U : Matrix ι ι ℂ) = 1 := by
        simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
      have hV : (V : Matrix κ κ ℂ) * star (V : Matrix κ κ ℂ) = 1 := by
        simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self V
      rw [hU, hV]
      exact Matrix.one_kronecker_one (m := ι) (n := κ)⟩

/-- Entropy can be evaluated using any unitary diagonalization, without sorting the eigenvalues. -/
theorem DensityMatrix.entropy_eq_shannon_of_diagonalization
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι)
    (p : ι → ℝ) (U : unitary (Matrix ι ι ℂ))
    (h : ρ.matrix = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i => (p i : ℂ)) *
      (star U : Matrix ι ι ℂ)) : ρ.vonNeumann = shannon p := by
  have hc : ρ.matrix.charpoly = (Matrix.diagonal (fun i => (p i : ℂ))).charpoly := by
    rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hr : ρ.matrix.charpoly.roots =
      Multiset.map (fun i => (p i : ℂ)) Finset.univ.val := by
    rw [hc, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have he := ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hr] at he
  have hs := congrArg (fun s : Multiset ℂ =>
    (s.map (fun z => z.re * Real.log z.re)).sum) he
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hs
  change (∑ i, p i * Real.log (p i)) =
    ∑ i, ρ.weights i * Real.log (ρ.weights i) at hs
  exact congrArg Neg.neg hs.symm

set_option maxHeartbeats 1000000 in
/-- The quantum entropy additivity law used for Bell output tensor blocks. -/
theorem DensityMatrix.tensor_entropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    (ρ.tensor σ).vonNeumann = ρ.vonNeumann + σ.vonNeumann := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let V := σ.positive.isHermitian.eigenvectorUnitary
  have hρ : ρ.matrix = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (ρ.weights i : ℂ)) * (star U : Matrix ι ι ℂ) :=
    ρ.positive.isHermitian.spectral_theorem
  have hσ : σ.matrix = (V : Matrix κ κ ℂ) *
      Matrix.diagonal (fun j => (σ.weights j : ℂ)) * (star V : Matrix κ κ ℂ) :=
    σ.positive.isHermitian.spectral_theorem
  have ht : (ρ.tensor σ).matrix = (tensorUnitary U V : Matrix _ _ ℂ) *
      Matrix.diagonal (fun ij : ι × κ => ((ρ.weights ij.1 * σ.weights ij.2 : ℝ) : ℂ)) *
      (star (tensorUnitary U V) : Matrix _ _ ℂ) := by
    rw [DensityMatrix.tensor_matrix, hρ, hσ,
      Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal]
    simp only [tensorUnitary, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Complex.ofReal_mul]
  have he := (ρ.tensor σ).entropy_eq_shannon_of_diagonalization
    (fun ij : ι × κ => ρ.weights ij.1 * σ.weights ij.2) (tensorUnitary U V) ht
  exact he.trans (shannon_product ρ.weights σ.weights ρ.weights_sum σ.weights_sum)

/-! ## Rectangular Gram matrices and pure-state reductions -/

/-- The spectral entropy can equally be evaluated from characteristic-polynomial roots. -/
theorem DensityMatrix.entropy_eq_neg_root_sum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) :
    ρ.vonNeumann =
      -(ρ.matrix.charpoly.roots.map (fun z : ℂ => z.re * Real.log z.re)).sum := by
  rw [ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rfl

/-- Adding arbitrary zero eigenvalues leaves entropy unchanged.
The polynomial identity is an algebraic relation, not an entropy hypothesis. -/
theorem DensityMatrix.entropy_eq_of_padded_charpoly
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ρ : DensityMatrix ι) (σ : DensityMatrix κ) (m n : ℕ)
    (h : (Polynomial.X : Polynomial ℂ) ^ m * ρ.matrix.charpoly =
      (Polynomial.X : Polynomial ℂ) ^ n * σ.matrix.charpoly) :
    ρ.vonNeumann = σ.vonNeumann := by
  have hr := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero m Polynomial.X_ne_zero) ρ.matrix.charpoly_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero
      (pow_ne_zero n Polynomial.X_ne_zero) σ.matrix.charpoly_monic.ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hr
  have hs := congrArg (fun s : Multiset ℂ =>
    (s.map (fun z => z.re * Real.log z.re)).sum) hr
  simp [Multiset.nsmul_singleton, Multiset.map_replicate] at hs
  rw [ρ.entropy_eq_neg_root_sum, σ.entropy_eq_neg_root_sum]
  exact congrArg Neg.neg hs

/-- Left reduced state of a normalized bipartite pure vector represented as a coefficient matrix. -/
def bipartiteLeft {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (hnorm : (A * Aᴴ).trace = 1) : DensityMatrix ι where
  matrix := A * Aᴴ
  positive := Matrix.posSemidef_self_mul_conjTranspose A
  normalized := hnorm

/-- Right Gram state. Its transpose is the right physical reduction under
the coefficient convention; entropy is invariant under that conjugation. -/
def bipartiteRight {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (hnorm : (A * Aᴴ).trace = 1) : DensityMatrix κ where
  matrix := Aᴴ * A
  positive := Matrix.posSemidef_conjTranspose_mul_self A
  normalized := by rw [Matrix.trace_mul_comm]; exact hnorm

/-- Schmidt entropy equality, including unequal dimensions and zero Schmidt coefficients. -/
theorem bipartite_entropy_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ)
    (hnorm : (A * Aᴴ).trace = 1) :
    (bipartiteLeft A hnorm).vonNeumann = (bipartiteRight A hnorm).vonNeumann := by
  apply DensityMatrix.entropy_eq_of_padded_charpoly _ _ (Fintype.card κ) (Fintype.card ι)
  exact Matrix.charpoly_mul_comm' A Aᴴ

/-- Entropy equality for the actual coefficient-basis left and right reduced matrices. -/
theorem bipartite_physical_reductions_entropy_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ)
    (hnorm : (A * Aᴴ).trace = 1) :
    (bipartiteLeft A hnorm).vonNeumann = (bipartiteRight A hnorm).conjugate.vonNeumann := by
  rw [DensityMatrix.conjugate_entropy]
  exact bipartite_entropy_eq A hnorm

end

end Nonadditivity.Entropy
end

section

/- Nonadditivity.EntropyMixtures -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Entropy monotonicity under diagonal pinching

These statements concern genuine finite complex density matrices and their
spectrally defined von Neumann entropy. The pinching inequality is derived
from the spectral theorem, unitarity, and scalar Jensen's inequality; it is
not supplied as a hypothesis.
-/

namespace Nonadditivity.EntropyMixtures

open scoped BigOperators ComplexOrder ComplexConjugate Matrix
open Nonadditivity.Entropy

noncomputable section

lemma shannon_eq_sum_negMulLog {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    shannon p = ∑ i, Real.negMulLog (p i) := by
  simp [shannon, Real.negMulLog, Finset.sum_neg_distrib]

/-- A doubly stochastic matrix increases Shannon entropy, including zero
weights. This result is independent of a quantum interpretation. -/
theorem shannon_le_of_doublyStochastic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (q : ι → κ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hrow : ∀ i, ∑ j, q i j = 1)
    (hcol : ∀ j, ∑ i, q i j = 1) :
    shannon p ≤ shannon (fun i => ∑ j, q i j * p j) := by
  classical
  have hj (i : ι) :
      (∑ j, q i j * Real.negMulLog (p j)) ≤ Real.negMulLog (∑ j, q i j * p j) := by
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := q i) (p := p)
      (fun j _ => hq i j) (hrow i) (fun j _ => hp j)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hj i)
  have hleft : (∑ i, ∑ j, q i j * Real.negMulLog (p j)) =
      ∑ j, Real.negMulLog (p j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul]
  rw [hleft] at hs
  simpa only [shannon_eq_sum_negMulLog] using hs

/-- Shannon entropy is concave for finite nonnegative distributions. -/
theorem shannon_mixture_concave {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (q : κ → ι → ℝ) (hq : ∀ j i, 0 ≤ q j i) :
    (∑ j, p j * shannon (q j)) ≤ shannon (fun i => ∑ j, p j * q j i) := by
  classical
  have hj (i : ι) :
      (∑ j, p j * Real.negMulLog (q j i)) ≤ Real.negMulLog (∑ j, p j * q j i) := by
    simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := p) (p := fun j => q j i)
      (fun j _ => hp j) hsum (fun j _ => hq j i)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hj i)
  rw [Finset.sum_comm] at hs
  simpa only [shannon_eq_sum_negMulLog, Finset.mul_sum] using hs

/-- Squared matrix-entry moduli of a genuine unitary. -/
def unitaryWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (i j : ι) : ℝ :=
  Complex.normSq ((U : Matrix ι ι ℂ) i j)

lemma unitaryWeights_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (i j : ι) : 0 ≤ unitaryWeights U i j :=
  Complex.normSq_nonneg _

lemma unitaryWeights_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (i : ι) : ∑ j, unitaryWeights U i j = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) (Unitary.coe_mul_star_self U)
  simpa [unitaryWeights, Matrix.mul_apply, Matrix.star_apply, Complex.mul_conj] using h

lemma unitaryWeights_col_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitary (Matrix ι ι ℂ)) (j : ι) : ∑ i, unitaryWeights U i j = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) (Unitary.coe_star_mul_self U)
  simpa [unitaryWeights, Matrix.mul_apply, Matrix.star_apply, mul_comm, Complex.mul_conj] using h

/-- The diagonal entries of a unitarily conjugated real diagonal matrix are
exactly its unistochastic averages. -/
lemma diagonal_unitary_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (U : unitary (Matrix ι ι ℂ)) (i : ι) :
    (((U : Matrix ι ι ℂ) * Matrix.diagonal (fun j => (p j : ℂ)) *
      (star U : Matrix ι ι ℂ)) i i).re = ∑ j, unitaryWeights U i j * p j := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]
  rw [← Complex.coe_reAddGroupHom, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((U : Matrix ι ι ℂ) i j * (p j : ℂ)) *
    star ((U : Matrix ι ι ℂ) i j)).re = _
  have hm : (((U : Matrix ι ι ℂ) i j * (p j : ℂ)) *
      star ((U : Matrix ι ι ℂ) i j)) =
      (((U : Matrix ι ι ℂ) i j * star ((U : Matrix ι ι ℂ) i j)) * (p j : ℂ)) := by ring
  rw [hm]
  simp [unitaryWeights, Complex.mul_conj]

/-- Genuine von Neumann entropy is at most the Shannon entropy of diagonal
measurement probabilities in any fixed orthonormal basis. -/
theorem DensityMatrix.vonNeumann_le_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) :
    ρ.vonNeumann ≤ shannon (fun i => (ρ.matrix i i).re) := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  have hd (i : ι) : (ρ.matrix i i).re = ∑ j, unitaryWeights U i j * ρ.weights j := by
    rw [ρ.positive.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    exact diagonal_unitary_conjugate ρ.weights U i
  change shannon ρ.weights ≤ _
  simp_rw [hd]
  exact shannon_le_of_doublyStochastic ρ.weights ρ.weights_nonneg
    (unitaryWeights U) (unitaryWeights_nonneg U) (unitaryWeights_row_sum U)
    (unitaryWeights_col_sum U)

/-- Genuine von Neumann entropy concavity. The hypothesis is an explicit
matrix convex-combination identity, not an entropy inequality. -/
theorem densityMatrix_entropy_concave {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hmixture : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) :
    (∑ j, p j * (σ j).vonNeumann) ≤ ρ.vonNeumann := by
  classical
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let V := star U
  let τ (j : κ) := (σ j).unitaryConjugate V
  have hdiag : (ρ.unitaryConjugate V).matrix =
      Matrix.diagonal (fun i => (ρ.weights i : ℂ)) :=
    ρ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hmat : (ρ.unitaryConjugate V).matrix = ∑ j, (p j : ℂ) • (τ j).matrix := by
    change (V : Matrix ι ι ℂ) * ρ.matrix * (star V : Matrix ι ι ℂ) = _
    rw [hmixture, Matrix.mul_sum, Matrix.sum_mul]
    simp only [τ, DensityMatrix.unitaryConjugate, Matrix.mul_smul, Matrix.smul_mul]
  have hd (i : ι) : ρ.weights i = ∑ j, p j * ((τ j).matrix i i).re := by
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) (hdiag.symm.trans hmat)
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re] using h
  have hnonneg (j : κ) (i : ι) : 0 ≤ ((τ j).matrix i i).re :=
    (Complex.nonneg_iff.mp (τ j).positive.diag_nonneg).1
  calc
    (∑ j, p j * (σ j).vonNeumann) = ∑ j, p j * (τ j).vonNeumann := by
      simp only [τ, DensityMatrix.unitaryConjugate_entropy]
    _ ≤ ∑ j, p j * shannon (fun i => ((τ j).matrix i i).re) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (DensityMatrix.vonNeumann_le_diagonal (τ j)) (hp j))
    _ ≤ shannon (fun i => ∑ j, p j * ((τ j).matrix i i).re) :=
      shannon_mixture_concave p hp hsum _ hnonneg
    _ = ρ.vonNeumann := by
      simp_rw [← hd]
      rfl

/-- Concavity stated for the verified state mixture constructor. -/
theorem densityMatrix_mixture_entropy_concave {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (σ : κ → DensityMatrix ι) :
    (∑ j, p j * (σ j).vonNeumann) ≤ (DensityMatrix.mixture p hp hsum σ).vonNeumann :=
  densityMatrix_entropy_concave _ σ p hp hsum rfl

lemma rightGram_diagonal_re {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℂ) (j : κ) :
    ((Aᴴ * A) j j).re = ∑ i, Complex.normSq (A i j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, Complex.mul_conj]

/-- The entropy of an actual normalized Gram output is bounded by the
Shannon entropy of its column squared norms. This is the pure-ensemble
entropy bound without any assumed entropy law. -/
theorem bipartiteLeft_entropy_le_shannon {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) (hnorm : (A * Aᴴ).trace = 1)
    (p : κ → ℝ) (hcolumns : ∀ j, ∑ i, Complex.normSq (A i j) = p j) :
    (bipartiteLeft A hnorm).vonNeumann ≤ shannon p := by
  calc
    (bipartiteLeft A hnorm).vonNeumann = (bipartiteRight A hnorm).vonNeumann :=
      bipartite_entropy_eq A hnorm
    _ ≤ shannon (fun j => ((bipartiteRight A hnorm).matrix j j).re) :=
      DensityMatrix.vonNeumann_le_diagonal (bipartiteRight A hnorm)
    _ = shannon p := by
      congr 1
      funext j
      exact (rightGram_diagonal_re A j).trans (hcolumns j)

/-- Shannon's finite conditional chain rule, including zero weights. -/
theorem shannon_joint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℝ) (q : κ → ι → ℝ) (hq : ∀ j, ∑ i, q j i = 1) :
    shannon (fun ji : κ × ι => p ji.1 * q ji.1 ji.2) =
      shannon p + ∑ j, p j * shannon (q j) := by
  simp only [shannon_eq_sum_negMulLog, Fintype.sum_prod_type, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq, one_mul]

/-- A concrete amplitude matrix refining each mixed component into its
spectral pure-state ensemble. -/
def ensembleAmplitude {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (p : κ → ℝ) (σ : κ → DensityMatrix ι) : Matrix ι (κ × ι) ℂ :=
  fun i jk => (Real.sqrt (p jk.1 * (σ jk.1).weights jk.2) : ℂ) *
    ((σ jk.1).positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i jk.2

lemma densityMatrix_spectral_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) (i l : ι) :
    ρ.matrix i l = ∑ k,
      (ρ.positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i k *
      (ρ.weights k : ℂ) *
      star ((ρ.positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) l k) := by
  conv_lhs =>
    rw [ρ.positive.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply,
      Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply]
  rfl

lemma ensembleAmplitude_term {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (σ : κ → DensityMatrix ι)
    (i l : ι) (j : κ) (k : ι) :
    ensembleAmplitude p σ i (j,k) * star (ensembleAmplitude p σ l (j,k)) =
      (p j : ℂ) *
      (((σ j).positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i k *
      ((σ j).weights k : ℂ) *
      star (((σ j).positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) l k)) := by
  have hw : 0 ≤ p j * (σ j).weights k := mul_nonneg (hp j) ((σ j).weights_nonneg k)
  have hs : (Real.sqrt (p j * (σ j).weights k) : ℂ) *
      (Real.sqrt (p j * (σ j).weights k) : ℂ) = (p j * (σ j).weights k : ℝ) := by
    exact_mod_cast Real.mul_self_sqrt hw
  simp only [ensembleAmplitude, star_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (p j * (σ j).weights k) : ℂ) *
      (Real.sqrt (p j * (σ j).weights k) : ℂ)) *
      (((σ j).positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) i k *
        conj (((σ j).positive.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) l k)) := by ring
    _ = _ := by rw [hs, Complex.ofReal_mul]; ring

/-- The left Gram matrix of the actual spectral refinement is the original
convex combination of density matrices. -/
lemma ensembleAmplitude_leftGram {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (σ : κ → DensityMatrix ι) :
    ensembleAmplitude p σ * (ensembleAmplitude p σ)ᴴ =
      ∑ j, (p j : ℂ) • (σ j).matrix := by
  classical
  ext i l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [ensembleAmplitude_term p hp σ i l]
  simp only [← Finset.mul_sum, ← densityMatrix_spectral_entry]

lemma ensembleAmplitude_columns_normSq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (σ : κ → DensityMatrix ι)
    (j : κ) (k : ι) :
    (∑ i, Complex.normSq (ensembleAmplitude p σ i (j,k))) = p j * (σ j).weights k := by
  have hw : 0 ≤ p j * (σ j).weights k := mul_nonneg (hp j) ((σ j).weights_nonneg k)
  simp only [ensembleAmplitude, Complex.normSq_mul, Complex.normSq_ofReal,
    Real.mul_self_sqrt hw]
  rw [← Finset.mul_sum]
  have hc := unitaryWeights_col_sum (σ j).positive.isHermitian.eigenvectorUnitary k
  unfold unitaryWeights at hc
  rw [hc, mul_one]

/-- Genuine quantum entropy of mixing, proved by spectral refinement into a
normalized rectangular amplitude matrix, equality of its two Gram entropies,
and the already proved diagonal pinching bound. Zero weights are allowed. -/
theorem densityMatrix_mixture_entropy_upper {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (σ : κ → DensityMatrix ι) :
    (DensityMatrix.mixture p hp hsum σ).vonNeumann ≤
      shannon p + ∑ j, p j * (σ j).vonNeumann := by
  let A := ensembleAmplitude p σ
  have hleft : A * Aᴴ = (DensityMatrix.mixture p hp hsum σ).matrix :=
    ensembleAmplitude_leftGram p hp σ
  have hn : (A * Aᴴ).trace = 1 := by
    rw [hleft]
    exact (DensityMatrix.mixture p hp hsum σ).normalized
  have hstate : bipartiteLeft A hn = DensityMatrix.mixture p hp hsum σ :=
    DensityMatrix.ext hleft
  have hb := bipartiteLeft_entropy_le_shannon A hn
    (fun jk : κ × ι => p jk.1 * (σ jk.1).weights jk.2)
    (fun jk => ensembleAmplitude_columns_normSq p hp σ jk.1 jk.2)
  rw [hstate, shannon_joint p (fun j => (σ j).weights) (fun j => (σ j).weights_sum)] at hb
  exact hb

end

end Nonadditivity.EntropyMixtures
end

section

/- Nonadditivity.PureChannelEntropy -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Entropy equality of channel and complementary outputs for pure inputs

The coefficient matrix is constructed explicitly from the actual Kraus
operators. The two output matrices are identified with its two Gram matrices;
the entropy equality then follows from the proved rectangular spectral theorem.
-/

namespace Nonadditivity.Channels

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

theorem densityMatrix_ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) (h : ρ.matrix = σ.matrix) : ρ = σ := by
  cases ρ with
  | mk A hA htrA =>
    cases σ with
    | mk B hB htrB =>
      change A = B at h
      subst B
      rfl

/-- The actual rank-one input density matrix of a normalized finite vector. -/
def pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) : DensityMatrix ι where
  matrix := Matrix.vecMulVec v (star v)
  positive := Matrix.posSemidef_vecMulVec_self_star v
  normalized := by
    have h : ∑ i, (Complex.normSq (v i) : ℂ) = 1 := by exact_mod_cast hv
    change (∑ i, v i * star (v i)) = 1
    have hterm (i : ι) : v i * star (v i) = (Complex.normSq (v i) : ℂ) :=
      Complex.mul_conj (v i)
    simp_rw [hterm]
    exact h

/-- Every actual normalized rank-one density matrix has zero von Neumann entropy. -/
theorem pureState_entropy_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    (pureState v hv).vonNeumann = 0 := by
  let A : Matrix ι Unit ℂ := Matrix.of fun i _ => v i
  have hA : (pureState v hv).matrix = A * Aᴴ := by
    ext i j
    simp [pureState, A, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
  have hn : (A * Aᴴ).trace = 1 := by
    rw [← hA]
    exact (pureState v hv).normalized
  have hs : pureState v hv = bipartiteLeft A hn :=
    densityMatrix_ext _ _ hA
  rw [hs, bipartite_entropy_eq]
  apply le_antisymm
  · simpa using (bipartiteRight A hn).vonNeumann_le_log_dim
  · exact (bipartiteRight A hn).vonNeumann_nonneg

namespace KrausChannel

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ] [DecidableEq κ]

/-- Pure Stinespring output as an output-by-environment coefficient matrix. -/
def pureCoefficients (T : KrausChannel ι ο κ) (v : ι → ℂ) : Matrix ο κ ℂ :=
  fun b e => (T.kraus e *ᵥ v) b

omit [DecidableEq ο] [DecidableEq κ] in
/-- The system output is the left Gram matrix of the explicit Stinespring coefficients. -/
theorem map_rankOne_eq_gram (T : KrausChannel ι ο κ) (v : ι → ℂ) :
    T.map (Matrix.vecMulVec v (star v)) =
      T.pureCoefficients v * (T.pureCoefficients v)ᴴ := by
  simp only [map, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  ext b c
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, pureCoefficients,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, Matrix.mulVec,
    dotProduct, Pi.star_apply, star_sum, star_mul]

omit [DecidableEq ο] [DecidableEq κ] in
/-- The environment output is the transpose of the right Gram matrix. -/
theorem complementary_map_rankOne_eq_gram (T : KrausChannel ι ο κ) (v : ι → ℂ) :
    T.complementary.map (Matrix.vecMulVec v (star v)) =
      ((T.pureCoefficients v)ᴴ * T.pureCoefficients v).transpose := by
  rw [T.complementary.map_rankOne_eq_gram]
  ext e f
  simp [pureCoefficients, complementary, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, mul_comm]

omit [DecidableEq ο] [DecidableEq κ] in
/-- Kraus completeness and input normalization imply normalization of the coefficient matrix. -/
theorem pureCoefficients_normalized (T : KrausChannel ι ο κ) (v : ι → ℂ)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    (T.pureCoefficients v * (T.pureCoefficients v)ᴴ).trace = 1 := by
  rw [← T.map_rankOne_eq_gram v, T.trace_map]
  exact (pureState v hv).normalized

/-- Actual pure-input channel/complement entropy equality; no Schmidt equality is assumed. -/
theorem pure_output_complementary_entropy_eq (T : KrausChannel ι ο κ) (v : ι → ℂ)
    (hv : ∑ i, Complex.normSq (v i) = 1) :
    (T.output (pureState v hv)).vonNeumann =
      (T.complementary.output (pureState v hv)).vonNeumann := by
  let A := T.pureCoefficients v
  let hn := T.pureCoefficients_normalized v hv
  have hleft : T.output (pureState v hv) = bipartiteLeft A hn := by
    apply densityMatrix_ext
    exact T.map_rankOne_eq_gram v
  have hright : T.complementary.output (pureState v hv) =
      (bipartiteRight A hn).conjugate := by
    apply densityMatrix_ext
    exact T.complementary_map_rankOne_eq_gram v
  rw [hleft, hright]
  exact bipartite_physical_reductions_entropy_eq A hn

end KrausChannel

end

end Nonadditivity.Channels
end


