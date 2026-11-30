-- Prove2me | solution 1 for PI.MultFromLatWork.symD_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:06:57.204756+00:00
-- url     : https://prove2.me/submissions/2da45e87-7c46-4d42-8998-4b8f2e7468c0

import Mathlib
import Definitions.hex_39.hex_07.Def_Formalism_PeriodIntegrals_LatCountG
import Definitions.hex_4d.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeMultiplicity_EncardLeOfFinset
import Theorems.hex_26.hex_4e.Thm_PI_MultFromLatWork_symD_set_inv
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Matrix
open scoped ENNReal
noncomputable section
open PI PI.MultFromLatWork
open Formalism.REAL
namespace PI.MultFromLatWork
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (g : UJ ε) : PI.symD ε g⁻¹ = PI.symD ε g := by
  unfold PI.symD
  congr 1
  apply Set.Subset.antisymm
  · simpa only [inv_inv] using symD_set_inv g⁻¹
  · exact symD_set_inv g
end PI.MultFromLatWork
