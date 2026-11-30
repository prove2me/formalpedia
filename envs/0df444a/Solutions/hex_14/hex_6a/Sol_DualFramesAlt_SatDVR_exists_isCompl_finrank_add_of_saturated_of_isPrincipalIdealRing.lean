-- Prove2me | solution 1 for DualFramesAlt.SatDVR.exists_isCompl_finrank_add_of_saturated_of_isPrincipalIdealRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:02.417634+00:00
-- url     : https://prove2.me/submissions/dccb53e3-e71b-480a-87f1-c476dac64475

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Theorems.hex_a3.hex_2b.Thm_DualFramesAlt_SatDVR_exists_isCompl_of_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
namespace DualFramesAlt.SatDVR
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O]
    [IsPrincipalIdealRing O] {r : ℕ} (L' : Submodule O (Fin r → O))
    (hsat : ∀ (a : O) (x : Fin r → O), a ≠ 0 → a • x ∈ L' → x ∈ L') :
    ∃ L₂ : Submodule O (Fin r → O), IsCompl L' L₂ ∧
      Module.finrank O L₂ + Module.finrank O L' = r := by
  obtain ⟨L₂, h⟩ := exists_isCompl_of_sat L' hsat
  refine ⟨L₂, h, ?_⟩
  have h1 := Submodule.finrank_quotient_add_finrank L'
  rw [Module.finrank_fin_fun] at h1
  rw [← (Submodule.quotientEquivOfIsCompl L' L₂ h).finrank_eq]
  exact h1
end DualFramesAlt.SatDVR
