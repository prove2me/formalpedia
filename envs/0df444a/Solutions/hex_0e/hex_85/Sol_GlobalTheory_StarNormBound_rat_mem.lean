-- Prove2me | solution 1 for GlobalTheory.StarNormBound.rat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:53:56.623435+00:00
-- url     : https://prove2.me/submissions/5c421824-8788-4b6d-a3d8-5a687ac0e551

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_ce.hex_68.Thm_GlobalTheory_StarNormBound_norm_mem
import Theorems.hex_c9.hex_10.Thm_GlobalTheory_StarNormBound_rat_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.StarNormBound
theorem _root_.solution {q : ℚ} (hq : 0 ≤ q) : (q : E) ∈ normSums σ := by
  have h1 : (1 : E) ∈ normSums σ := by simpa using norm_mem σ 1
  simpa using rat_mul_mem σ hq h1
end GlobalTheory.StarNormBound
