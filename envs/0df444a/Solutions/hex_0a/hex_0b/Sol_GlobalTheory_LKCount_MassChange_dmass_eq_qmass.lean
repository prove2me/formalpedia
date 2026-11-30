-- Prove2me | solution 1 for GlobalTheory.LKCount.MassChange.dmass_eq_qmass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:02.074599+00:00
-- url     : https://prove2.me/submissions/4acbce22-6a92-44b3-8325-b9932175085c

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_77.hex_5e.Thm_GlobalTheory_LKCount_MassChange_card_stab_dq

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
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {H : Type} [Group H]
namespace GlobalTheory.LKCount.MassChange
theorem _root_.solution (A C : Subgroup H) : dmass A C = qmass A (H ⧸ C) := by
  unfold dmass qmass
  rw [← finsum_comp_equiv (dqEquiv A C)]
  refine finsum_congr fun q => ?_
  rw [card_stab_dq]
end GlobalTheory.LKCount.MassChange
