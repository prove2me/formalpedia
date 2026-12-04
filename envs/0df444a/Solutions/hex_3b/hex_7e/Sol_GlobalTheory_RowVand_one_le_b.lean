-- Prove2me | solution 1 for GlobalTheory.RowVand.one_le_b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:28.251572+00:00
-- url     : https://prove2.me/submissions/16c62ea1-b3b4-4907-8148-f88b4fa2caf9

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
import Theorems.hex_ca.hex_ce.Thm_GlobalTheory_RowVand_b_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.RowVand
open Formalism.FourierDecayAlt Finset
theorem solution (c : Sz.Cfg) (hc : c.Ok) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ c.m) : 1 ≤ c.b j := by
  exact le_trans hc.hb1 (b_le c hc 1 j le_rfl h1 h2)
