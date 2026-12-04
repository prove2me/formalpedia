-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.stEB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T11:13:57.175768+00:00
-- url     : https://prove2.me/submissions/94308b30-97b9-4782-b57c-ee4e6d303b8f

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_21.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PBConjTranspose
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_4c.hex_ff.Thm_GlobalTheory_PsCo_Pc3_continuous_pB
import Theorems.hex_a9.hex_9d.Thm_GlobalTheory_PsCo_Pc3_pB_conjTranspose
import Theorems.hex_de.hex_41.Thm_GlobalTheory_PsCo_Pc3_pB_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM inG Jm)
open GlobalTheory.PsCo.Pc1
open scoped Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
variable {n : ℕ}
private theorem blockInLieAlgebra (ε : Fin n → Bool) (B : Mode ε → ℂ) : inG ε (pB ε B) := by
  unfold inG
  rw [pB_conjTranspose]
  ext a b
  simp only [Matrix.add_apply, Matrix.zero_apply, Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : ε a = ε b
  · rw [pB_ne ε B a b h]; simp
  · cases ha : ε a <;> cases hb : ε b <;> simp_all

private theorem blockExpMatrix (ε : Fin n → Bool) (B : Mode ε → ℂ) : toM (eB ε B) = NormedSpace.exp (pB ε B) := by
  have h := blockInLieAlgebra ε B
  rw [eB, Formalism.REAL.expG, dif_pos h]
  change (Matrix.isUnit_exp (((1 : ℝ) : ℂ) • pB ε B)).unit.val = _
  rw [IsUnit.unit_spec]
  simp
private theorem blockZero (ε : Fin n → Bool) : pB ε 0 = 0 := by
  ext a b; simp only [pB]; split_ifs <;> simp

private theorem matrixOfInverse (ε : Fin n → Bool) (g : UJ ε) : toM g⁻¹ = (toM g)⁻¹ := by
  show (((g : (Matrix (Fin n) (Fin n) ℂ)ˣ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = _
  rw [Matrix.coe_units_inv]


theorem solution : StEB := by
  intro n ε
  refine ⟨?_, ?_, fun B => ⟨blockExpMatrix ε B, ?_⟩⟩
  · rw [(Formalism.REAL.isClosedEmbeddingMatrix n ε).1.isEmbedding.continuous_iff]
    change Continuous fun B => toM (eB ε B)
    simp_rw [blockExpMatrix]
    have hc : Continuous (NormedSpace.exp : Mat n → Mat n) := by
      letI := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
      letI := Matrix.linftyOpNormedAlgebra (n := Fin n) (R := ℚ) (α := ℂ)
      exact @NormedSpace.exp_continuous (Matrix (Fin n) (Fin n) ℂ) _ _
        (inferInstanceAs (CompleteSpace (Fin n → Fin n → ℂ)))
    exact hc.comp (continuous_pB ε)
  · apply Subtype.ext; apply Units.ext
    change toM (eB ε 0) = 1
    rw [blockExpMatrix, blockZero, NormedSpace.exp_zero]
  · rw [matrixOfInverse, blockExpMatrix]
    rw [Matrix.exp_neg]
