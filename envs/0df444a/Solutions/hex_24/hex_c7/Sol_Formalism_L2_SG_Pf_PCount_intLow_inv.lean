-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.intLow_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:13:35.712872+00:00
-- url     : https://prove2.me/submissions/cc9a61ed-025b-4bfb-bdc5-bf2911c7c7f9

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_b1.hex_19.Thm_Formalism_L2_SG_Pf_PCount_adj_mem_R
import Theorems.hex_f5.hex_cb.Thm_Formalism_L2_SG_Pf_PCount_isLo_inv
import Theorems.hex_7e.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_lo__b36284fb18a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E} {n : ℕ}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {l : Matrix (Fin n) (Fin n) E} (h : TieN.IntLow M l) : TieN.IntLow M l⁻¹ := by
  have hL : IsLo l := ⟨h.1, h.2.1⟩
  have hi := isLo_inv hL
  refine ⟨hi.1, hi.2, fun a b => ?_⟩
  rw [Matrix.inv_def, det_lo' hL, Ring.inverse_one, one_smul]
  exact adj_mem_R _ h.2.2 a b
end Formalism.L2.SG.Pf.PCount
