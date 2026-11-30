-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.GenPf.mem_or_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:31:15.289484+00:00
-- url     : https://prove2.me/submissions/6a0d410f-a1f5-442e-953a-e8125f4f99f0

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.GenPf
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) (x : ↥LL.1) :
    x ∈ OL LL ∨ x⁻¹ ∈ OL LL := by
  by_cases hx : x = 0
  · left; rw [hx]; exact zero_mem _
  rw [← P.v_O, ← P.v_O]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hs : P.v LL x + P.v LL x⁻¹ = 0 := by
    rw [← AddValuation.map_mul, mul_inv_cancel₀ hx, AddValuation.map_one]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h1)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h2)
  rw [← ha, ← hc] at hs
  rw [← ha] at h1
  rw [← hc] at h2
  have h1' : a < 0 := by exact_mod_cast h1
  have h2' : c < 0 := by exact_mod_cast h2
  have hs' : a + c = 0 := by exact_mod_cast hs
  linarith
end Formalism.MainNotions.N.Ln34.GenPf
