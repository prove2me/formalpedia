-- Prove2me | solution 1 for GlobalTheory.JumpSets.block_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:12.417483+00:00
-- url     : https://prove2.me/submissions/9816f1d5-3909-43a2-80d8-3b4313ecf169

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_2e.hex_30.Thm_GlobalTheory_JumpSets_jp_block_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.JumpSets
theorem _root_.solution (a : ℤ) : ((a : ℚ) ∈ blockJ D ↔ 0 ≤ a ∧ a < (D.R.t : ℤ)) := by
  rw [jp_block_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    have h' : a = (c : ℤ) := by exact_mod_cast h
    omega
  · rintro ⟨h0, h1⟩
    refine ⟨a.toNat, by omega, ?_⟩
    have h2 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h0
    exact_mod_cast h2.symm
end GlobalTheory.JumpSets
