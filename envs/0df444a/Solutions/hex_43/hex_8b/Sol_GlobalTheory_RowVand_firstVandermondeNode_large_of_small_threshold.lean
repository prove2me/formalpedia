-- Prove2me | solution 1 for GlobalTheory.RowVand.firstVandermondeNode_large_of_small_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:47.56752+00:00
-- url     : https://prove2.me/submissions/a56b2ce8-0374-458a-9557-cb017e0eea98

import Mathlib
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstVandermondeNodeLargeOfSmallThreshold
import Theorems.hex_69.hex_e1.Thm_Formalism_FourierDecayAlt_P_A6x9_hb1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
namespace GlobalTheory.RowVand
theorem _root_.solution (c : Sz.Cfg) (hc : c.Ok) (hs : c.vth ≤ 1 / 10) : 40 * c.m * c.k * c.Del ≤ c.b 1 := by
  have hb : 0 < c.b 1 := lt_of_lt_of_le one_pos hc.hb1
  unfold Sz.Cfg.vth at hs
  rw [div_le_iff₀ hb] at hs
  linarith
end GlobalTheory.RowVand
