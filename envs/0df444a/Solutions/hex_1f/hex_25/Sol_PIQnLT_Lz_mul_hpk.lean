-- Prove2me | solution 1 for PIQnLT.Lz_mul_hpk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:41:40.364126+00:00
-- url     : https://prove2.me/submissions/f97d6d90-f3ac-4dfa-b25d-23800ddd5653

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_6a.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_ExpLz
import Definitions.hex_f1.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_LzConjTranspose
import Theorems.hex_71.hex_52.Thm_PIQnLT_lev_in
import Theorems.hex_0b.hex_fb.Thm_PIQnLT_cases_lev
import Theorems.hex_af.hex_58.Thm_PIQnLT_Lz_lev
import Theorems.hex_c9.hex_8f.Thm_PIQnLT_Lz_out_left
import Theorems.hex_5e.hex_85.Thm_PIQnLT_Lz_out_right
import Theorems.hex_84.hex_06.Thm_PIQnLT_hpk_in_out
import Theorems.hex_0d.hex_6c.Thm_PIQnLT_hpk_lev
import Theorems.hex_a4.hex_1b.Thm_PIQnLT_sum_lev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PIQnLT
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
namespace PIQnLT
theorem _root_.solution (W : Matrix (Fin (2 * r' + k + 1)) (Fin (2 * r' + k + 1)) ℂ) :
    Lz k i r' W * Hpk k (i + r') = Lz k i r' (W * Hpk k r') := by
  ext p q
  rw [Matrix.mul_apply, sum_lev (fun s => Lz k i r' W p s * Hpk k (i + r') s q)
    (fun s hs => by simp only [Lz_out_right W p s hs, zero_mul])]
  rcases cases_lev q with ⟨q', rfl⟩ | hq
  · rcases cases_lev p with ⟨p', rfl⟩ | hp
    · simp only [hpk_lev, Lz_lev, Matrix.mul_apply]
    · simp only [Lz_out_left _ _ _ hp, zero_mul, Finset.sum_const_zero]
  · simp only [hpk_in_out _ q (lev_in _) hq, mul_zero, Finset.sum_const_zero, Lz_out_right _ _ _ hq]
end PIQnLT
