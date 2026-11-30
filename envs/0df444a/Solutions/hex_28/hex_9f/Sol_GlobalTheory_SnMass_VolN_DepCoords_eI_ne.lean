-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.eI_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:22.793582+00:00
-- url     : https://prove2.me/submissions/c7279259-d228-4734-82f3-88293890415b

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_09.hex_63.Thm_GlobalTheory_SnMass_VolN_DepCoords_eI_val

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
theorem _root_.solution {s t : Fin r} (h : s ≠ t) : eI k r s ≠ eI k r t := by
  intro h'
  apply h
  apply Fin.ext
  have := congrArg Fin.val h'
  rwa [eI_val, eI_val] at this
end GlobalTheory.SnMass.VolN.DepCoords
