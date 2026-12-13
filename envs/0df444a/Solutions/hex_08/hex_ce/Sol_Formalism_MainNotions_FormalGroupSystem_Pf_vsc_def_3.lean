-- Prove2me | solution 3 for Formalism.MainNotions.FormalGroupSystem.Pf.vsc_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:50:49.864706+00:00
-- url     : https://prove2.me/submissions/5c566c0f-d9a2-41f0-9d87-bd092ab506ad

import Mathlib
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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
