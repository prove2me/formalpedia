-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntCong.clear_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:47:41.250314+00:00
-- url     : https://prove2.me/submissions/8d0ba55b-ce2e-415e-99a4-8640ec07cb3e

import Mathlib
import Definitions.hex_f6.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLat
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_24.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfCong
import Theorems.hex_0e.hex_fe.Thm_Formalism_L2_SG_Pf_StabIntCong_pow_mem_ddS
import Theorems.hex_6b.hex_c3.Thm_Formalism_L2_SG_Pf_StabIntLat_ddS_ne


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntCong
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.Pf.StabIntCong
theorem _root_.solution (k : ℕ) {x : D.host.E} (hx : x ∈ ddPow D k) :
    ((Ideal.absNorm (ddI D) : ℕ) : D.host.E) ^ k * x ∈ (1 : FI D) := by
  have := FractionalIdeal.mul_mem_mul (pow_mem_ddS k) hx
  unfold ddPow at this
  rwa [← zpow_natCast, ← zpow_add₀ (ddS_ne (D := D)), add_neg_cancel, zpow_zero] at this
end Formalism.L2.SG.Pf.StabIntCong
