-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.oneT_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:37.873151+00:00
-- url     : https://prove2.me/submissions/5bf59156-2094-47a4-8001-a17fc6f7970e

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution {C : ℝ} {k r f : ℕ} {b g Gam : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hG : 0 ≤ Gam) :
    0 ≤ oneT C k r f b g Gam := by
  unfold oneT
  have hH : 0 ≤ Formalism.HermitianLatticeCounting.LatticeSumBounds.bigH C (2 * r + 2) f b := by
    unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.bigH
    exact Real.rpow_nonneg hb.le _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC _) (Real.rpow_nonneg hH _)) hG)
    (Real.exp_pos _).le) (Real.sqrt_nonneg _)
end Formalism.L2.SG.LoopsCut
