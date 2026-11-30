-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:52:13.667756+00:00
-- url     : https://prove2.me/submissions/16005b09-8834-46e4-ac45-99554026fdd5

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def
import Theorems.hex_a0.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_iff
import Theorems.hex_3e.hex_61.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_of_zpow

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
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x y : X.G.Kf} {g h : ℝ} (hx : X.vGeK x g)
    (hy : X.vGeK y h) : X.vGeK (x * y) (g + h) := by
  obtain ⟨a, rfl⟩ := (vGeK_iff X).1 hx
  obtain ⟨b, rfl⟩ := (vGeK_iff X).1 hy
  refine vGeK_of_zpow X hfr (n := ⌈g * (X.eO : ℝ)⌉ + ⌈h * (X.eO : ℝ)⌉) (a * b) ?_ ?_
  · push_cast
    rw [add_mul]
    linarith [Int.le_ceil (g * (X.eO : ℝ)), Int.le_ceil (h * (X.eO : ℝ))]
  · rw [vsc_def, vsc_def, zpow_add₀ (piK_ne X hfr), map_mul]
    ring
end Formalism.MainNotions.FormalGroupSystem.Pf
