-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.rel_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:39:16.147118+00:00
-- url     : https://prove2.me/submissions/ba20160d-630f-4115-82dc-999ee763cfe0

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_7e.hex_63.Thm_GlobalTheory_SBInvSpan_int_neg
import Theorems.hex_ef.hex_06.Thm_GlobalTheory_SBInvSpan_int_mul
import Theorems.hex_3f.hex_2e.Thm_GlobalTheory_SBInvSpan_exists_int_inv_one_add_small

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p : Type} [Fintype m] [DecidableEq m]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {t c : k} (hv : valuation k t < 1) {X Y : Matrix m p k} (h : Rel t c X Y) : Rel t c Y X := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  have hsmall : ∀ i j, valuation k ((t • A) i j) < 1 := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]
    calc valuation k t * valuation k (A i j) ≤ valuation k t * 1 :=
          mul_le_mul' le_rfl ((Valuation.mem_integer_iff _ _).1 (hA i j))
      _ < 1 := by rwa [mul_one]
  obtain ⟨N, hNi, hN⟩ := exists_int_inv_one_add_small (t • A) hsmall
  have hN' : N * (1 + t • A) = 1 := mul_eq_one_comm.1 hN
  have P : N + t • (A * N) = 1 := by
    rw [← hN, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have Q : N + t • (N * A) = 1 := by
    rw [← hN', Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  refine ⟨-(A * N), -(N * B), int_neg (int_mul hA hNi), int_neg (int_mul hNi hB), ?_⟩
  have hQ' : A * N * X + t • (A * N * A * X) = A * X := by
    have : A * ((N + t • (N * A)) * X) = A * N * X + t • (A * N * A * X) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← this, Q, Matrix.one_mul]
  have hP' : N * B + t • (A * N * B) = B := by
    have : (N + t • (A * N)) * B = N * B + t • (A * N * B) := by
      simp only [Matrix.add_mul, Matrix.smul_mul]
    rw [← this, P, Matrix.one_mul]
  have key : X + t • (A * X + c • B) + t • (-(A * N) * (X + t • (A * X + c • B)) + c • -(N * B)) =
      X + t • (A * X - (A * N * X + t • (A * N * A * X))) + (t * c) • (B - (N * B + t • (A * N * B))) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.neg_mul, Matrix.mul_neg, smul_add, smul_neg, smul_sub]
    module
  rw [key, hQ', hP']
  simp
end GlobalTheory.SBInvSpan
