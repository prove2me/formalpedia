-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.vsc_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:55:13.690133+00:00
-- url     : https://prove2.me/submissions/de6afd93-a0c1-4d62-ab50-76e00f85e1d1

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
theorem solution (g : ℝ) : X.vsc g = piK X ^ (⌈g * (X.eO : ℝ)⌉) := by 
  rfl
