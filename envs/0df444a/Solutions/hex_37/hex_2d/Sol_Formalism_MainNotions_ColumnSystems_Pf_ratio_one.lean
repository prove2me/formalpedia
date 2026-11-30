-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ratio_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:28:39.404529+00:00
-- url     : https://prove2.me/submissions/c9155fc1-6a61-4e79-ab66-15765f595b74

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {n : ℕ} {i j : Fin n} (h : i < j) (x : ℚ) :
    (x - x + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) / (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) = 1 := by
  have h1 : ((i : ℕ) : ℚ) < ((j : ℕ) : ℚ) := by exact_mod_cast h
  have h2 : ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ) ≠ 0 := by linarith
  rw [sub_self, zero_add]
  exact div_self h2
end Formalism.MainNotions.ColumnSystems.Pf
