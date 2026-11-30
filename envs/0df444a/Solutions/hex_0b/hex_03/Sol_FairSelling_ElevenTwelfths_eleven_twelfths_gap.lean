-- Prove2me | solution 1 for FairSelling.ElevenTwelfths.eleven_twelfths_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:52:10.07906+00:00
-- url     : https://prove2.me/submissions/93a862e8-0051-43b1-9780-48c5f85184a7

import Mathlib
import Definitions.hex_2c.hex_14.Def_RequestProject_ThreeAgents
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
import Definitions.hex_7b.hex_52.Def_RequestProject_ElevenTwelfths
import Theorems.hex_df.hex_76.Thm_FairSelling_ElevenTwelfths_instV_nonneg
import Theorems.hex_4c.hex_6e.Thm_FairSelling_ElevenTwelfths_instP_nonneg
import Theorems.hex_c2.hex_96.Thm_FairSelling_ElevenTwelfths_no_rho_MMS_three_eight

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.ElevenTwelfths
open FeigeNorkin
namespace FairSelling.ElevenTwelfths
theorem _root_.solution {ρ : ℝ} (hρ : 11/12 < ρ) :
    ∃ (v : Fin 3 → Fin 8 → ℝ) (p : Fin 8 → ℝ),
      (∀ i g, 0 ≤ v i g) ∧ (∀ g, 0 ≤ p g) ∧
      ∀ o : Outcome (Fin 8) 3, o.Valid p →
        ∃ i, util (v i) o i < ρ * MMS 3 (v i) p := by
  refine ⟨instV, instP (min (ρ - 11/12) 1 / 12), instV_nonneg, instP_nonneg ?_,
    no_rho_MMS_three_eight hρ⟩
  have : 0 < min (ρ - 11/12) 1 := lt_min (by linarith) one_pos
  positivity
end FairSelling.ElevenTwelfths
