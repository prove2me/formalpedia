-- Prove2me | solution 1 for GlobalTheory.JumpSets.jumpCount_t_add_one_lt_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:58:27.87286+00:00
-- url     : https://prove2.me/submissions/9974e026-357f-4801-aa13-7e6a7797eee2

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts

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
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
namespace GlobalTheory.JumpSets
theorem _root_.solution (F : JFacts L j ρ) : (D.R.t : ℚ) + 1 < sz D j ρ := by
  have h1 := F.s_gt
  have h2 := F.t_le_eta
  have h3 := F.Sc_pos
  have h4 : (1 : ℝ) ≤ D.R.t := by exact_mod_cast F.t_pos
  have : (((D.R.t : ℚ) + 1 : ℚ) : ℝ) < ((sz D j ρ : ℚ) : ℝ) := by push_cast; linarith
  exact_mod_cast this
end GlobalTheory.JumpSets
