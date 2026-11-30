-- Prove2me | solution 1 for PI.LocCntLat.GE.mem_spanE_of_mem_MMo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:28:31.863057+00:00
-- url     : https://prove2.me/submissions/8188edf9-2ca2-45a8-80f1-50b3308d2ba7

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf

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
open PI PI.LocCntLat PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace PI.LocCntLat.GE
theorem _root_.solution (H : HermSp M V) {r : ℕ} (t : Term V M r) {m : V} (hm : m ∈ MMo H t) :
    m ∈ Submodule.span E (Set.range (H.MMfam t)) := by
  exact (Submodule.span_le (p := (Submodule.span E (Set.range (H.MMfam t))).restrictScalars M.L.O)).2
    Submodule.subset_span hm
end PI.LocCntLat.GE
