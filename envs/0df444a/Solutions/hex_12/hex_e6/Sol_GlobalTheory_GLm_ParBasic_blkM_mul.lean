-- Prove2me | solution 1 for GlobalTheory.GLm.ParBasic.blkM_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:16:25.402763+00:00
-- url     : https://prove2.me/submissions/82f7aac8-a1f9-414c-a298-502d987d986b

import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParBasic

section
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
theorem aux_blk (A A' : Mt g a) (B B' : Matrix (Fin a) (Fin b) (ZMod g)) (D D' : Mt g b) :
    blkM A B D * blkM A' B' D' = blkM (A * A') (A * B' + B * D') (D * D') := by
  unfold GlobalTheory.GLm.ParBasic.blkM
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem aux_decomp (x : Mt g (a + b)) (hx : InPar a x) :
    x = blkM (tl a x) (Matrix.of fun i j => x (Fin.castAdd b i) (Fin.natAdd a j)) (br a b x) ∧
    (∀ i j, tl a x i j = x (Fin.castAdd b i) (Fin.castAdd b j)) ∧
    ∀ i j, br a b x i j = x (Fin.natAdd a i) (Fin.natAdd a j) := by
  have t : ∀ i j, tl a x i j = x (Fin.castAdd b i) (Fin.castAdd b j) := by
    intro i j
    unfold GlobalTheory.GLq.tl Formalism.MainNotions.ArithmeticCylinders.entN
    rw [dif_pos]
    · rfl
    · exact ⟨by omega, by omega⟩
  have u : ∀ i j, br a b x i j = x (Fin.natAdd a i) (Fin.natAdd a j) := by
    intro i j
    unfold GlobalTheory.GLq.br Formalism.MainNotions.ArithmeticCylinders.entN
    rw [dif_pos]
    · rfl
    · exact ⟨by omega, by omega⟩
  refine ⟨?_, t, u⟩
  ext p q
  obtain ⟨p', rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨q', rfl⟩ := finSumFinEquiv.surjective q
  unfold GlobalTheory.GLm.ParBasic.blkM
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p' with i | i <;> rcases q' with j | j
  · simp [t]
  · simp
  · rw [Matrix.fromBlocks_apply₂₁]
    refine hx _ _ ?_ ?_
    · simp
    · simp
  · simp [u]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParBasic
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
theorem _root_.solution (A A' : Mt g a) (B B' : Matrix (Fin a) (Fin b) (ZMod g)) (D D' : Mt g b) :
    blkM A B D * blkM A' B' D' = blkM (A * A') (A * B' + B * D') (D * D')  := by
  exact aux_blk A A' B B' D D'

