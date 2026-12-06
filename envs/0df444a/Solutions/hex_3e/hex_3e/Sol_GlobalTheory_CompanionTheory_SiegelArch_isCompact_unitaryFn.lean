-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelArch.isCompact_unitaryFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:50.048036+00:00
-- url     : https://prove2.me/submissions/2fd49ff2-6b7b-4099-8068-43eac01e6c51

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
namespace GlobalTheory.CompanionTheory.SiegelArch
theorem _root_.solution (n : ℕ) :
    IsCompact {U : Fin n → Fin n → ℂ | (Matrix.of U)ᴴ * Matrix.of U = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hc : Continuous fun U : Fin n → Fin n → ℂ => (Matrix.of U : Matrix (Fin n) (Fin n) ℂ) := continuous_id
    exact isClosed_eq (hc.matrix_conjTranspose.matrix_mul hc) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → Fin n → ℂ)) (r := 1)).subset fun U hU => ?_
    have hu : (Matrix.of U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      Matrix.mem_unitaryGroup_iff'.2 hU
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    exact entry_norm_bound_of_unitary hu i j
end GlobalTheory.CompanionTheory.SiegelArch
