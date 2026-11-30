-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:25:51.840685+00:00
-- url     : https://prove2.me/submissions/9895aeec-e993-4998-a8fe-be92a45f865b

import Mathlib
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Theorems.hex_e7.hex_f2.Thm_GlobalTheory_Cris_ExpBij_dpFil_anti
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_Cris_ExpBij_dpFil_le
import Theorems.hex_2e.hex_36.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr FubiniStudyChowHeightFormula₂.Adr.Fil
variable {B : Type} [CommRing B]
namespace FubiniStudyChowHeightFormula₂.Adr.Fil
theorem _root_.solution {J : Ideal B} (δ : DividedPowers J) (N : ℕ) (hN : 1 ≤ N) :
    δ.IsSubDPIdeal (fil δ N) := by
  refine ⟨ExpBij.dpFil_le δ hN, fun n hn j hj ↦ ?_⟩
  have h := ExpBij.dpow_mem_dpFil_mul δ hN hj n
  exact ExpBij.dpFil_anti δ (Nat.le_mul_of_pos_left N (Nat.pos_of_ne_zero hn)) h
end FubiniStudyChowHeightFormula₂.Adr.Fil
