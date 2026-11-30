-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_Fil_nil_of_lev_5b55885a0d96
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:05.734586+00:00
-- url     : https://prove2.me/submissions/97cd7b09-fc4b-4254-80cb-06ac2b27e6e3

import Mathlib
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal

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
theorem _root_.solution {J : Ideal B} {δ : DividedPowers J} {n : ℕ} (h : IsLev δ n) : IsNilDP δ :=
  ⟨n, fun l h1 h2 ↦ by
    have : _ ∈ fil δ n := Ideal.subset_span ⟨l, h1, h2, rfl⟩
    rwa [show fil δ n = ⊥ from h, Ideal.mem_bot] at this⟩
end FubiniStudyChowHeightFormula₂.Adr.Fil
