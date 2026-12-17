-- Prove2me | solution 2 for GlobalTheory.T.exists_solve_mvPowerSeries_matrix_identity_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:31:05.954369+00:00
-- url     : https://prove2.me/submissions/e519ef26-5d45-4b3e-9362-b09e47c4d66b

import Mathlib
import Definitions.hex_5a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolveMvPowerSeriesMatrixIdentityConst
import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_cc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolveMvPowerSeriesMatrixIdentityConstStatement
import Theorems.hex_7c.hex_63.Thm_GlobalTheory_powerSeries_matrix_solve
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (R : Type) [CommRing R] (J : Fin n → Fin n → MvPowerSeries (Fin n) R), (∀ i j, MvPowerSeries.constantCoeff (J i j) = if i = j then 1 else 0) → ∀ b : Fin n → MvPowerSeries (Fin n) R, ∃ G : Fin n → MvPowerSeries (Fin n) R, ∀ i, ∑ j, G j * J i j = b i := by
  first | exact @GlobalTheory.powerSeries_matrix_solve | exact GlobalTheory.powerSeries_matrix_solve | (intros; apply GlobalTheory.powerSeries_matrix_solve <;> assumption)
end _root_.GlobalTheory.T
