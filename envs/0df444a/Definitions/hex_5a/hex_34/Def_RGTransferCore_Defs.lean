-- Prove2me | Definitions.hex_5a.hex_34.Def_RGTransferCore_Defs
-- name    : RGTransferCore_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T10:16:14.226295+00:00
-- url     : https://prove2.me/theorems/5a343ae3-f27d-5095-b501-c18fe863a01b
-- title:
--   Normalized two-state transfer and diagonal-rate core
-- statement:
--   The real two-state projections, transfer and spin matrices, diagonal coefficient function, mesh-scaled logarithmic rate, and lattice gap used by the scoped transfer results. Supporting matrix identities are definitions-side infrastructure, not a Wilson/OS construction.
-- source:
--   Direct development, results/yang-mills-spectral/OneBlock.lean (source SHA-256 cb25ec1a23364a25bab6f0140f965da28a97f3fb6d86bd82de499f30f58e3291); scoped finite matrix and real-analytic calculations, with no Wilson/OS construction claimed.

import Mathlib

namespace YangMills.RGRedTeam

open scoped BigOperators
open Filter Topology

/-- Uniform-stationary vacuum averaging on the two-state space. -/
noncomputable def vacuumProj : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 2, (1 : ℝ) / 2; (1 : ℝ) / 2, (1 : ℝ) / 2]

/-- Orthogonal complement of the constant vectors in the stationary inner product. -/
noncomputable def excitedProj : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ) / 2, -(1 : ℝ) / 2; -(1 : ℝ) / 2, (1 : ℝ) / 2]

/-- Reversible two-state transfer matrix, with stationary law `(1/2,1/2)`. -/
noncomputable def transfer (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + l) / 2, (1 - l) / 2; (1 - l) / 2, (1 + l) / 2]

/-- The centered spin spans the nonvacuum sector. -/
def spin : Fin 2 → ℝ := ![1, -1]

lemma vacuumProj_mul_vacuumProj : vacuumProj * vacuumProj = vacuumProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vacuumProj, Matrix.mul_apply, Fin.sum_univ_two]

lemma excitedProj_mul_excitedProj : excitedProj * excitedProj = excitedProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [excitedProj, Matrix.mul_apply, Fin.sum_univ_two]

lemma vacuumProj_mul_excitedProj : vacuumProj * excitedProj = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vacuumProj, excitedProj, Matrix.mul_apply, Fin.sum_univ_two]

lemma excitedProj_mul_vacuumProj : excitedProj * vacuumProj = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vacuumProj, excitedProj, Matrix.mul_apply, Fin.sum_univ_two]

/-- Spectral decomposition of the transfer matrix; no bare absolute-value
majorant is used in the subsequent decimation calculation. -/
lemma transfer_eq (l : ℝ) :
    transfer l = vacuumProj + l • excitedProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, vacuumProj, excitedProj] <;> ring

lemma vacuumProj_mul_transfer (l : ℝ) : vacuumProj * transfer l = vacuumProj := by
  rw [transfer_eq, Matrix.mul_add, Matrix.mul_smul,
    vacuumProj_mul_vacuumProj, vacuumProj_mul_excitedProj]
  simp

lemma excitedProj_mul_transfer (l : ℝ) :
    excitedProj * transfer l = l • excitedProj := by
  rw [transfer_eq, Matrix.mul_add, Matrix.mul_smul,
    excitedProj_mul_vacuumProj, excitedProj_mul_excitedProj]
  simp

/-- Exact one-step decimation: eliminating every odd site squares the
nonvacuum eigenvalue and leaves the vacuum sector unchanged. -/
lemma transfer_mul_transfer (l : ℝ) :
    transfer l * transfer l = transfer (l * l) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma transfer_mulVec_spin (l : ℝ) :
    (transfer l).mulVec spin = l • spin := by
  ext i
  fin_cases i <;>
    simp [transfer, spin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma vacuumProj_mulVec_spin : vacuumProj.mulVec spin = 0 := by
  ext i
  fin_cases i <;>
    simp [vacuumProj, spin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma excitedProj_mulVec_spin : excitedProj.mulVec spin = spin := by
  ext i
  fin_cases i <;>
    simp [excitedProj, spin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma transfer_pow_mulVec_spin (l : ℝ) (n : ℕ) :
    (transfer l ^ n).mulVec spin = (l ^ n) • spin := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, transfer_mulVec_spin,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- Diagonal, vacuum-subtracted stationary correlation of the real observable
`c • spin`, including the variance at step zero. -/
noncomputable def diagonal (c l : ℝ) (n : ℕ) : ℝ :=
  (c ^ 2 / 2) * ∑ i, spin i * ((transfer l ^ n).mulVec spin) i

lemma diagonal_eq (c l : ℝ) (n : ℕ) :
    diagonal c l n = c ^ 2 * l ^ n := by
  rw [diagonal, transfer_pow_mulVec_spin]
  simp [spin, Fin.sum_univ_two]
  ring

lemma diagonal_nonneg (c l : ℝ) (hl : 0 ≤ l) (n : ℕ) :
    0 ≤ diagonal c l n := by
  rw [diagonal_eq]
  exact mul_nonneg (sq_nonneg c) (pow_nonneg hl n)

/-- One lattice step has physical duration `s`; this is neither Langevin time
nor a lattice-distance variable. -/
noncomputable def physicalRate (l s : ℝ) : ℝ := -Real.log l / s



/-- Coefficient renormalization changes the initial diagonal norm by a square,
while decimation changes the temporal eigenvalue as proved above. -/
lemma diagonal_decimate (c r l : ℝ) (n : ℕ) :
    diagonal (r * c) (l * l) n = r ^ 2 * diagonal c l (2 * n) := by
  rw [diagonal_eq, diagonal_eq, pow_mul]
  ring










/-- Dimensionless one-step lattice gap. -/
noncomputable def latticeGap (l : ℝ) : ℝ := -Real.log l

lemma physicalRate_eq (l s : ℝ) : physicalRate l s = latticeGap l / s := rfl

lemma diagonal_eq_exp {c l : ℝ} (hl : 0 < l) (n : ℕ) :
    diagonal c l n = c ^ 2 * Real.exp (-latticeGap l * (n : ℝ)) := by
  rw [diagonal_eq]
  calc
    c ^ 2 * l ^ n = c ^ 2 * (Real.exp (Real.log l)) ^ n := by rw [Real.exp_log hl]
    _ = c ^ 2 * Real.exp ((n : ℝ) * Real.log l) := by rw [Real.exp_nat_mul]
    _ = c ^ 2 * Real.exp (-latticeGap l * (n : ℝ)) := by
      unfold latticeGap
      congr 2
      ring














end YangMills.RGRedTeam


