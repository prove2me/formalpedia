-- Prove2me | solution 1 for PI.OddDualWeyl.highestWeightDual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:11:25.085598+00:00
-- url     : https://prove2.me/submissions/e53e7df7-4b92-4aa2-bd33-e521941b8976

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_48.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_MnrUpdateEqZero
import Definitions.hex_2e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_HighestWeightDualOf
import Theorems.hex_96.hex_47.Thm_PI_OddDualWeyl_LowA_dualSub_C
import Theorems.hex_e7.hex_6a.Thm_PI_OddDualWeyl_LowA_prodStar
import Theorems.hex_3f.hex_9d.Thm_PI_OddDualWeyl_Low_pw_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl
namespace PI.OddDualWeyl
theorem _root_.solution (h : JacRev) : W4hw := by
  intro R _ m lam hlam
  have hJ := fun s : Fin (m + 1) => h R (m + 1) s.val s.isLt
  choose u hu hD using hJ
  obtain ⟨U, hU, hprod⟩ := PI.OddDualWeyl.LowA.prodStar (R := R) lam hlam 1
    (fun s => dualSub R (m + 1) (pMinor R Fin.revPerm (s.val + 1) s.isLt)) u hu hD
  refine ⟨U, hU, ?_⟩
  have hC : C U * C U = (1 : MvPolynomial (Fin (m + 1) × Fin (m + 1)) R) := by
    rw [← map_mul]
    rcases hU with rfl | rfl <;> simp
  unfold Rel low pw
  rw [map_mul, PI.OddDualWeyl.LowA.dualSub_C, map_prod]
  simp_rw [map_pow]
  rw [hprod, PI.OddDualWeyl.Low.pw_one, ← mul_assoc, ← mul_assoc, hC, one_mul]
end PI.OddDualWeyl
