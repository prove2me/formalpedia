-- Prove2me | solution 1 for GlobalTheory.EX.modRow_of_rowq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:25:51.914925+00:00
-- url     : https://prove2.me/submissions/e6e2b02a-f0e7-47da-b243-b98749190897

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Theorems.hex_da.hex_6e.Thm_GlobalTheory_EX_PairWin_z_log_sq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
namespace GlobalTheory.EX
theorem _root_.solution {s : Scale} {Y : ℝ} {n q d : ℕ} (hY : PairWin s Y) (hn : 1 ≤ n) (hd : 100 ≤ d)
    (h : Rowq Y s.eps n q d) : ModRow s (4 * n * q * d) d := by
  obtain ⟨hq, -, -, -, hd', hd16, -, -, -, -, hN⟩ := h
  have h0 : 0 ≤ s.x ^ (s.eps / 5) * Real.log s.x ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (by linarith [s.one_lt_alt]) _) (sq_nonneg _)
  have h1 := hY.z_log_sq_le
  have hq0 := hq.pos
  refine ⟨hd', by omega, hd, by positivity, Dvd.intro_left _ rfl, ?_⟩
  push_cast
  nlinarith
end GlobalTheory.EX
