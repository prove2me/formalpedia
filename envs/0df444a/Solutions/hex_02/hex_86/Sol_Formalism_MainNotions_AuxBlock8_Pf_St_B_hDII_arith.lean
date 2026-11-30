-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.B.hDII_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:51.657207+00:00
-- url     : https://prove2.me/submissions/75f94f1f-1012-4eb9-a0a4-fbe9821bd890

import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_31.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNumB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St Formalism.MainNotions.AuxBlock8.Pf.St.B
namespace Formalism.MainNotions.AuxBlock8.Pf.St.B
theorem _root_.solution (Y DII N1 r k lb : ℝ) (hY : 130 ≤ Y) (a1 : 0 ≤ DII) (b1 : DII ≤ Y) (a2 : 0 ≤ N1) (b2 : N1 ≤ Y)
    (a3 : 0 ≤ r) (b3 : r ≤ Y) (a4 : 0 ≤ k) (b4 : k ≤ Y) (a5 : 0 ≤ lb) (b5 : lb ≤ Y) :
    DII * (N1 ^ 3 + r ^ 5 + k ^ 2) * lb ≤ Y ^ 8 := by
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have h1 : DII * (N1 ^ 3 + r ^ 5 + k ^ 2) * lb ≤ Y * (Y ^ 3 + Y ^ 5 + Y ^ 2) * Y := by gcongr
  have h2 : Y * (Y ^ 3 + Y ^ 5 + Y ^ 2) * Y = Y ^ 5 + Y ^ 7 + Y ^ 4 := by ring
  have p5 : Y ^ 5 ≤ Y ^ 7 := pow_le_pow_right₀ hY1 (by norm_num)
  have p4 : Y ^ 4 ≤ Y ^ 7 := pow_le_pow_right₀ hY1 (by norm_num)
  have p8 : 130 * Y ^ 7 ≤ Y ^ 8 := by
    calc 130 * Y ^ 7 ≤ Y * Y ^ 7 := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = Y ^ 8 := by ring
  have : 0 ≤ Y ^ 7 := by positivity
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.St.B
