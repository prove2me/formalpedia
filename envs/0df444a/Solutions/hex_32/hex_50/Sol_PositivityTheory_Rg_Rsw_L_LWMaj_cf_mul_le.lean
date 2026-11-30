-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.cf_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:51:05.560803+00:00
-- url     : https://prove2.me/submissions/febe78cf-6e41-4d63-8357-56375d6d4664

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
import Theorems.hex_51.hex_30.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_mem_env_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z]
variable {S : Set (Z → ℂ)} {B : ℕ → ℝ}
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) (N j : ℕ) :
    cf S j * ((2 : ℝ) ^ j) ^ N ≤ 2 ^ N * max (B N) 0 := by
  have hp : (0 : ℝ) < ((2 : ℝ) ^ j) ^ N := by positivity
  rw [← le_div_iff₀ hp]
  refine csSup_le (Set.insert_nonempty 0 _) fun r hr => ?_
  rw [le_div_iff₀ hp]
  exact mem_env_le hB N j r hr
end PositivityTheory.Rg.Rsw.L.LWMaj
