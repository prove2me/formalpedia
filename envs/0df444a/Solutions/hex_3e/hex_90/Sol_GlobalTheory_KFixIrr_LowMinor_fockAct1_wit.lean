-- Prove2me | solution 1 for GlobalTheory.KFixIrr.LowMinor.fockAct1_wit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:03:10.61093+00:00
-- url     : https://prove2.me/submissions/3bc6e4a5-e108-409f-87c9-eb21ec941634

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Theorems.hex_45.hex_a2.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_Eab_wit
import Theorems.hex_d8.hex_86.Thm_GlobalTheory_KFixIrr_LowMinor_sameBlock_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}
theorem solution (h : P ≤ R) (h' : Q ≤ S) (k k' : ℕ) (x : ℚ) (hk : x - cPair R S = k)
    (hk' : x + cPair R S = k') (Z : Mat P Q) (hZ : IsKC Z) :
    fockAct1 P Q R S Z (wit P Q R S h h' k k') = ((x : ℂ) * Z.trace) • wit P Q R S h h' k k' := by
  have hZs : Z = ∑ a, ∑ b, Z a b • Eab a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp only [Eab, Matrix.smul_single, smul_eq_mul, mul_one]
  have term : ∀ a b : Ix P Q, Z a b • fockAct1 P Q R S (Eab a b) (wit P Q R S h h' k k') =
      (if a = b then Z a a * (x : ℂ) else 0) • wit P Q R S h h' k k' := by
    intro a b
    by_cases hs : sameBlock a b
    · rw [fockAct1_Eab_wit h h' k k' x hk hk' a b hs, smul_smul]
      split_ifs with e
      · subst e; rfl
      · simp
    · have hab : a ≠ b := by rintro rfl; exact hs (sameBlock_self a)
      rw [hZ a b hs, zero_smul, if_neg hab, zero_smul]
  conv_lhs => rw [hZs]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, term]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_smul, Matrix.trace, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by simp [Matrix.diag, mul_comm]
