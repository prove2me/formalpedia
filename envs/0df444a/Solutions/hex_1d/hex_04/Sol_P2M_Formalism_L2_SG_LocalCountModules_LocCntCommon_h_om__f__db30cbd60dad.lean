-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f__db30cbd60dad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:08:43.466132+00:00
-- url     : https://prove2.me/submissions/50e66deb-2523-4ce9-9a10-c9784367bb2f

import Definitions.hex_1a.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_GraphTransport
import Definitions.hex_0b.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_AdjLast
import Theorems.hex_39.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_adj_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution (f f' : Fin (r + 1) → V) (T' : F) (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T')
    (hD0 : H.Dl f f' r = 0) (b : Fin (r + 1)) : H.h (H.om' f f') (f' b) = 0 := by
  unfold HermSp.om'
  rw [h_sum_left]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hc : c = Fin.last r ∧ b = Fin.last r
  · obtain ⟨rfl, rfl⟩ := hc
    rw [adj_last, hD0, zero_mul]
  · rw [hF'.1 c b (not_and_or.mp hc), mul_zero]
end Formalism.L2.SG.LocalCountModules.LocCntCommon
