-- Prove2me | solution 1 for Formalism.L2.SG.Pf.OrderedProducts.expo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:44:46.72474+00:00
-- url     : https://prove2.me/submissions/1adf0359-58dc-447d-bba4-940f15546ef5

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (k r : ℕ) (T T' : ℝ)
namespace Formalism.L2.SG.Pf.OrderedProducts
theorem _root_.solution (k s x : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    2 * s * (2 * x + k + 1 + s - 3) = 2 * s * (k - 1) + 2 * s * (2 * x + s - 1) := by
  have h : 2 * x + k + 1 + s - 3 = (k - 1) + (2 * x + s - 1) := by omega
  rw [h, Nat.mul_add]
end Formalism.L2.SG.Pf.OrderedProducts
