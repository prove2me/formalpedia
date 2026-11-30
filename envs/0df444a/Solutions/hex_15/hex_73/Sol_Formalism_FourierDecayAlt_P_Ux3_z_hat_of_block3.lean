-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Ux3.z_hat_of_block3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T16:50:45.770288+00:00
-- url     : https://prove2.me/submissions/911b5203-f2c5-42c0-9697-363bc9b7fd03

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Theorems.hex_f9.hex_8f.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_mul
import Theorems.hex_9a.hex_b9.Thm_Formalism_FourierDecayAlt_P_Ux3_hpkBlocks
import Theorems.hex_fc.hex_02.Thm_Formalism_FourierDecayAlt_P_Ux3_fm_eq
import Theorems.hex_7d.hex_b7.Thm_Formalism_FourierDecayAlt_P_Ux3_fq_of_block3
import Theorems.hex_d8.hex_5d.Thm_Formalism_QuantumDeterminants_Zhat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux3
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Ux3
theorem _root_.solution (z z' : Fin (2 * (j + ρ) + k + 1) → ℂ) (hz : inWb k (j + ρ) z) (hz' : inWb k (j + ρ) z')
    (product_first_partition : Matrix (Fin j) (Fin j) ℂ) (sizeConstantAtParamsWeight : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ) (flipOneThree : Matrix (Fin j) (Fin j) ℂ)
    (placeRankTwoOne : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ) (TaylorLogMetric : B.Mat k ρ) (flipTwoThree : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ)
    (BlochKatoReduction : Matrix (Fin j) (Fin j) ℂ) (SumRepresentations : Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ) (ArithmeticCylinders : Matrix (Fin j) (Fin j) ℂ) :
    Zhat k (j + ρ) z z' (blk3 product_first_partition sizeConstantAtParamsWeight flipOneThree placeRankTwoOne TaylorLogMetric flipTwoThree BlochKatoReduction SumRepresentations ArithmeticCylinders) =
      Matrix.reindex (eC j ρ) (eC j ρ) (Matrix.fromBlocks (G.wMat j * BlochKatoReduction)
        (G.wMat j * SumRepresentations * Formalism.QuantumDeterminants.Fm k ρ (lowV k j ρ z'))
        ((Formalism.QuantumDeterminants.Fm k ρ (lowV k j ρ z))ᴴ * (Hpk k ρ * placeRankTwoOne))
        ((Formalism.QuantumDeterminants.Fm k ρ (lowV k j ρ z))ᴴ * (Hpk k ρ * TaylorLogMetric) * Formalism.QuantumDeterminants.Fm k ρ (lowV k j ρ z'))) := by
  rw [Formalism.QuantumDeterminants.Zhat_eq, Matrix.mul_assoc ((Formalism.QuantumDeterminants.Fm k (j + ρ) z)ᴴ), hpkBlocks, block3_mul, fm_eq z hz, fm_eq z' hz',
    fq_of_block3]
  congr 1
  simp
end Formalism.FourierDecayAlt.P.Ux3
