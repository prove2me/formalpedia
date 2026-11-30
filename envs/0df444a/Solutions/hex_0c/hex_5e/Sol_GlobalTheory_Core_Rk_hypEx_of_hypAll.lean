-- Prove2me | solution 1 for GlobalTheory.Core.Rk.hypEx_of_hypAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:38:59.910691+00:00
-- url     : https://prove2.me/submissions/125f59de-6c30-4f66-9535-029f1be92949

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
variable (Fam : ℝ → Type 1) (Cl : ∀ ε, Fam ε → Prop) (pts : ∀ ε, Fam ε → Pts) (Form : ℝ → Pts → Prop)
namespace GlobalTheory.Core.Rk
theorem _root_.solution (h : HypAll Fam Cl pts Form) (hi : ClsInhabited Fam Cl) : HypEx Fam Cl pts Form := by
  intro δ hδ
  obtain ⟨ε, h0, h1, h2, F, hF⟩ := hi δ hδ
  exact ⟨ε, h0, h1, h2, F, hF, h ε h0 h2 F hF⟩
end GlobalTheory.Core.Rk
