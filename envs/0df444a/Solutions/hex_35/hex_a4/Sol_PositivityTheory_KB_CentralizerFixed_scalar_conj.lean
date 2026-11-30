-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.scalar_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:29:53.085122+00:00
-- url     : https://prove2.me/submissions/9a892a60-e41c-4467-9b7f-47f7ae3e04cd

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {N : ℕ} (c : ℂ) (hc : c ≠ 0) (M : Matrix (Fin N) (Fin N) ℂ) :
    ((Matrix.scalar (Fin N) c)⁻¹)ᴴ * M * (Matrix.scalar (Fin N) c)⁻¹ =
      (((‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) • M := by
  have hinv : (Matrix.scalar (Fin N) c)⁻¹ = (c⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.scalar_apply, smul_mul_assoc, one_mul, ← Matrix.diagonal_smul]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hc]
  rw [hinv, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul]
  congr 1
  rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl
end PositivityTheory.KB.CentralizerFixed
