-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.scAt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:29.084256+00:00
-- url     : https://prove2.me/submissions/30d0d499-45f8-4c75-bb5b-c11f928c949d

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_8d.hex_08.Thm_Formalism_IndefR_Seed_FrmC_scJ_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (D : D7) (Pg : Finset (Pl D.host.E)) (j : ℕ) (PP : Pl D.host.E) (i : ℕ) : scAt D Pg j PP i ≠ 0 := by
  unfold scAt
  refine mul_ne_zero ?_ (scJ_ne D j i)
  split_ifs
  · refine pow_ne_zero _ (Nat.cast_ne_zero.mpr ?_)
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact PP.ne_bot
  · exact one_ne_zero
end Formalism.IndefR.Seed.FrmC
