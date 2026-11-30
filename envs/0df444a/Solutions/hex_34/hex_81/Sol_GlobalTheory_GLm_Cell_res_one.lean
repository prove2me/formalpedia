-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.res_one
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:22:16.747628+00:00
-- url     : https://prove2.me/submissions/d89c7dbe-58d8-4a4c-af4f-a6c752899538

import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell GlobalTheory.GLm.ParBasic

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
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem _root_.solution (a b : ℕ) (h₁ : Gn g a) (h₂ : Gn g b) : res a b (fun _ : Gn g (a + b) => (1 : ℂ)) h₁ h₂ = 1  := by
  have mkU : ∀ B : Matrix (Fin a) (Fin b) (ZMod g), ∃ u : Gn g (a + b), (u : Mt g (a + b)) = GlobalTheory.GLm.ParBasic.blkM (h₁ : Mt g a) B (h₂ : Mt g b) := by
    intro B
    have one : GlobalTheory.GLm.ParBasic.blkM (1 : Mt g a) (0 : Matrix (Fin a) (Fin b) (ZMod g)) (1 : Mt g b) = 1 := by
      unfold GlobalTheory.GLm.ParBasic.blkM
      rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    have r : GlobalTheory.GLm.ParBasic.blkM (h₁ : Mt g a) B (h₂ : Mt g b) *
        GlobalTheory.GLm.ParBasic.blkM ((h₁⁻¹ : Gn g a) : Mt g a) (-(((h₁⁻¹ : Gn g a) : Mt g a) * B * ((h₂⁻¹ : Gn g b) : Mt g b))) ((h₂⁻¹ : Gn g b) : Mt g b) = 1 := by
      rw [aux_blk, Units.mul_inv, Units.mul_inv]
      have : (h₁ : Mt g a) * -(((h₁⁻¹ : Gn g a) : Mt g a) * B * ((h₂⁻¹ : Gn g b) : Mt g b)) + B * ((h₂⁻¹ : Gn g b) : Mt g b) = 0 := by
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, neg_add_cancel]
      rw [this, one]
    exact ⟨⟨_, _, r, mul_eq_one_comm.mp r⟩, rfl⟩
  choose U hU using mkU
  have blocks : ∀ B, InPar a (U B : Mt g (a + b)) ∧ tl a (U B : Mt g (a + b)) = (h₁ : Mt g a) ∧
      br a b (U B : Mt g (a + b)) = (h₂ : Mt g b) := by
    intro B
    have par : InPar a (U B : Mt g (a + b)) := by
      rw [hU]
      intro p q hq hp
      obtain ⟨p', rfl⟩ := finSumFinEquiv.surjective p
      obtain ⟨q', rfl⟩ := finSumFinEquiv.surjective q
      rcases p' with i | i
      · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hp; omega
      rcases q' with j | j
      · unfold GlobalTheory.GLm.ParBasic.blkM
        rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁]
        rfl
      · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hq; omega
    obtain ⟨_, t, u⟩ := aux_decomp _ par
    refine ⟨par, ?_, ?_⟩
    · ext i j
      rw [t, hU]
      unfold GlobalTheory.GLm.ParBasic.blkM
      rw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
    · ext i j
      rw [u, hU]
      unfold GlobalTheory.GLm.ParBasic.blkM
      rw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
  have corner : ∀ B i j, (U B : Mt g (a + b)) (Fin.castAdd b i) (Fin.natAdd a j) = B i j := by
    intro B i j
    rw [hU]
    unfold GlobalTheory.GLm.ParBasic.blkM
    rw [Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂]
  have inj : Function.Injective U := by
    intro B B' h
    ext i j
    rw [← corner B i j, ← corner B' i j, h]
  have fil : (Finset.univ.filter fun x : Gn g (a + b) => InPar a (x : Mt g (a + b)) ∧ tl a (x : Mt g (a + b)) = (h₁ : Mt g a) ∧
      br a b (x : Mt g (a + b)) = (h₂ : Mt g b)) = Finset.univ.image U := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hp, ht, hb⟩
      refine ⟨Matrix.of fun i j => (x : Mt g (a + b)) (Fin.castAdd b i) (Fin.natAdd a j), Units.ext ?_⟩
      obtain ⟨ex, _, _⟩ := aux_decomp _ hp
      rw [hU, ← ht, ← hb]
      exact ex.symm
    · rintro ⟨B, rfl⟩
      exact blocks B
  have cnt : (Finset.univ.image U).card = g ^ (a * b) := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    refine (Fintype.card_congr (Matrix.of (m := Fin a) (n := Fin b) (α := ZMod g)).symm).trans ?_
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  unfold GlobalTheory.GLq.res
  rw [← Finset.sum_filter]
  have g0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : g.Prime).ne_zero
  have key : ∀ F : Finset (Gn g (a + b)), F = Finset.univ.image U →
      ((g : ℂ) ^ (a * b))⁻¹ * ∑ _x ∈ F, (1 : ℂ) = 1 := by
    intro F hF
    rw [hF, Finset.sum_const, cnt, nsmul_eq_mul, mul_one, Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero _ g0)]
  refine key _ ?_
  rw [← fil]

