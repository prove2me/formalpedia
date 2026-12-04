-- Prove2me | solution 1 for GlobalTheory.GLp.OneLabel.dg_neg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:08:47.214245+00:00
-- url     : https://prove2.me/submissions/784a9e56-24b6-4c17-a9b8-47d3c5a1add1

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_f6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariantStatement
import Definitions.hex_f6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CartanDecomposition
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.OneLabel
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
theorem solution (a : Fin n → ℤ) : dg g (-a) = (dg g a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  have hg : ((g : ℚ_[g])) ≠ 0 := by exact_mod_cast (Fact.out : g.Prime).ne_zero
  ext i j
  simp only [dg, Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.diagonal_mul_diagonal,
    Units.val_one, Pi.neg_apply]
  rw [Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [← zpow_add₀ hg]; simp
  · rfl
