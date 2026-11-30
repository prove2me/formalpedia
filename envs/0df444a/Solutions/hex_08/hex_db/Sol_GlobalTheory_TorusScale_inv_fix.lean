-- Prove2me | solution 1 for GlobalTheory.TorusScale.inv_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:10.608201+00:00
-- url     : https://prove2.me/submissions/4668728d-824d-4662-aa75-e02960b6e4e1

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_24.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTor
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Theorems.hex_e8.hex_9c.Thm_GlobalTheory_TorusScale_dS_ne
import Theorems.hex_66.hex_2c.Thm_GlobalTheory_TorusScale_dS_mid
import Theorems.hex_69.hex_82.Thm_GlobalTheory_TorusScale_diag_inv
import Theorems.hex_cd.hex_3b.Thm_GlobalTheory_TorusScale_diag_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusScale
variable {k r : ℕ}
namespace GlobalTheory.TorusScale
theorem _root_.solution {l : ℂ} (hl : l ≠ 0) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) :
    (diagonal (dS k r l))⁻¹ *ᵥ z = z := by
  rw [diag_inv _ (dS_ne hl)]
  exact diag_fix _ (fun i hi => by rw [dS_mid l i hi, inv_one]) hz
end GlobalTheory.TorusScale
