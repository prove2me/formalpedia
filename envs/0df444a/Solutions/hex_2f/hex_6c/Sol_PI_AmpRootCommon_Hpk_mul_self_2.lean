-- Prove2me | solution 2 for PI.AmpRootCommon.Hpk_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:40.199651+00:00
-- url     : https://prove2.me/submissions/aa860b64-0057-411b-a3dd-546d4eeee925

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Theorems.hex_f5.hex_6b.Thm_PI_AmpRootCommon_Hpk_apply
import Theorems.hex_ea.hex_7c.Thm_P2M_PI_AmpRootCommon_h__lt_7f29f6db3140
import Theorems.hex_5e.hex_39.Thm_P2M_PI_AmpRootCommon_h__h__fb320d5d6875
import Theorems.hex_62.hex_d7.Thm_P2M_PI_AmpRootCommon_hs_h__f98516a764ef
import Theorems.hex_56.hex_d0.Thm_PI_AmpRootCommon_hs_sq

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
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace PI.AmpRootCommon
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  ext i j
  have hi := i.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨hτ k r i.val, hτ_lt i.val hi⟩ : Fin (2 * r + k + 1))]
  · rw [Hpk_apply, Hpk_apply, Matrix.one_apply]
    show (if hτ k r i.val = hτ k r i.val then hs k r i.val else 0) *
      (if j.val = hτ k r (hτ k r i.val) then hs k r (hτ k r i.val) else 0) = if i = j then 1 else 0
    rw [if_pos rfl, hτ_hτ i.val hi, hs_hτ i.val hi]
    by_cases hij : i = j
    · rw [if_pos (congrArg Fin.val hij).symm, if_pos hij, hs_sq]
    · rw [if_neg (fun h => hij (Fin.ext h.symm)), if_neg hij, mul_zero]
  · intro l _ hl
    rw [Hpk_apply, if_neg (fun h => hl (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
end PI.AmpRootCommon
