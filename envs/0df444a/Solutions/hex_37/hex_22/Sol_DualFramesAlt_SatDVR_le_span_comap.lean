-- Prove2me | solution 1 for DualFramesAlt.SatDVR.le_span_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:29.238827+00:00
-- url     : https://prove2.me/submissions/a86f599b-9cb8-47f5-b7eb-bebbceb53cf7

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Theorems.hex_52.hex_2b.Thm_DualFramesAlt_SatDVR_algebraMap_ne_zero
import Theorems.hex_27.hex_f8.Thm_DualFramesAlt_SatDVR_exists_toK_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
namespace DualFramesAlt.SatDVR
theorem _root_.solution (W : Submodule K (Fin r → K)) :
    W ≤ Submodule.span K (toK O K r '' ((W.restrictScalars O).comap (toK O K r) : Set _)) := by
  intro y hy
  obtain ⟨d, hd, x, hx⟩ := exists_toK_eq_smul (O := O) y
  have hxW : x ∈ (W.restrictScalars O).comap (toK O K r) := by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, hx]
    exact W.smul_mem _ hy
  have hy' : y = (algebraMap O K d)⁻¹ • toK O K r x := by
    rw [hx, smul_smul, inv_mul_cancel₀ (algebraMap_ne_zero hd), one_smul]
  rw [hy']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hxW, rfl⟩)
end DualFramesAlt.SatDVR
