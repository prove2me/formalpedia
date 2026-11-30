-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.mir_mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:35:06.914422+00:00
-- url     : https://prove2.me/submissions/edb6a441-9b9d-41ff-b04a-629e147fc140

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_5c.hex_79.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_val_out
import Theorems.hex_c1.hex_5a.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_val_in

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}
namespace GlobalTheory.SnMass.VolN.DepCoords
theorem _root_.solution (i : Fin (2 * r + k + 1)) : mir k r (mir k r i) = i := by
  have hi := i.isLt
  by_cases h : i.val < r ∨ r + k < i.val
  · have h1 := mir_val_out h
    have h2 : (mir k r i).val < r ∨ r + k < (mir k r i).val := by omega
    apply Fin.ext
    rw [mir_val_out h2, h1]
    omega
  · rw [mir_val_in h, mir_val_in h]
end GlobalTheory.SnMass.VolN.DepCoords
