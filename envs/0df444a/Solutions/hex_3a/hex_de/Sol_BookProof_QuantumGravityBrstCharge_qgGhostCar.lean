-- Prove2me | solution 1 for BookProof.QuantumGravityBrstCharge.qgGhostCar
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T08:38:30.379418+00:00
-- url     : https://prove2.me/submissions/0b4c491a-9c88-4797-b778-4b58964f07ad

-- Generated from ChapterQuantumGravityBrstCharge.lean — solution of BookProof.QuantumGravityBrstCharge.qgGhostCar
import Mathlib
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Theorems.hex_4b.hex_85.Thm_BookProof_QuantumGravityBrstCharge_ghost_car
import Theorems.hex_f4.hex_7f.Thm_BookProof_QuantumGravityBrstCharge_ghostOp_mul
import Theorems.hex_9b.hex_bb.Thm_BookProof_QuantumGravityBrstCharge_ghostOp_add
import Theorems.hex_87.hex_18.Thm_BookProof_QuantumGravityBrstCharge_ghostOp_one
import Theorems.hex_24.hex_6a.Thm_BookProof_QuantumGravityBrstCharge_ghostOp_zero
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
open BookProof.QuantumGravityBrstCharge




open MvPolynomial BookProof.BRSTNilpotent BookProof.YangMillsHermite
open BookProof.QuantumGravity3DGauge

noncomputable section

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
variable {f : Fin n → Fin n → Fin n → ℝ} {G χ β : Fin n → R}
variable {d : ℕ}
variable {α : Type*}

set_option maxHeartbeats 1000000 in
theorem solution : GhostCAR qgChi qgBeta := by

  classical
  constructor
  · intro a b
    rw [qgChi, qgChi, ← ghostOp_mul, ← ghostOp_mul, ← ghostOp_add, ghost_car.chichi a b,
      ghostOp_zero]
  · intro a b
    rw [qgBeta, qgBeta, ← ghostOp_mul, ← ghostOp_mul, ← ghostOp_add, ghost_car.betabeta a b,
      ghostOp_zero]
  · intro a b
    rw [qgBeta, qgChi, ← ghostOp_mul, ← ghostOp_mul, ← ghostOp_add, ghost_car.betachi a b]
    by_cases h : a = b
    · simp [h, ghostOp_one]
    · simp [h, ghostOp_zero]
