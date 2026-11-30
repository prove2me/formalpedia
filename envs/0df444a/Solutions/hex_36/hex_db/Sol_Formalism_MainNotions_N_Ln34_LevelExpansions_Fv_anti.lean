-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.Fv_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:04.307589+00:00
-- url     : https://prove2.me/submissions/c64c960c-1529-41ee-b35a-dbc794300262

import Mathlib
import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open PowerSeries Finset
variable {LL V : Type*} [Field LL] [AddCommGroup V] [Module LL V] {ι : Type*} [Fintype ι]
variable {F : ℤ → Submodule LL V} {h : ℤ} {A : ι → PowerSeries LL} {v : ι → V}
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution : Antitone (Fv LL V) := by
  intro a b hab
  unfold Fv
  split_ifs <;> first | exact bot_le | exact le_top | (exfalso; omega)
end Formalism.MainNotions.N.Ln34.LevelExpansions
