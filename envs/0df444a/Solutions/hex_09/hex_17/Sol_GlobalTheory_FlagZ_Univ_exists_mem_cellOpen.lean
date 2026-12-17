-- Prove2me | solution 1 for GlobalTheory.FlagZ.Univ.exists_mem_cellOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:46.128569+00:00
-- url     : https://prove2.me/submissions/e8669ce2-0e5d-480d-9398-dec677cb9b92

import Mathlib
import Definitions.hex_12.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkStepMono
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqFlagPtOfIsLocalRing
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStalkColumnSpanStatement
import Definitions.hex_c7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagPointStalkStatement
import Definitions.hex_67.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFlagStalkSpanStatement
import Definitions.hex_fd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrameStatement
import Definitions.hex_19.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameMembershipStatement
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleFrameExistsStatement
import Definitions.hex_43.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExistsStatement
import Definitions.hex_fc.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalSubbundleRank
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a2.hex_e7.Thm_GlobalTheory_FlagZ_Univ_mem_cellOpen
import Theorems.hex_71.hex_f7.Thm_GlobalTheory_FlagZ_exists_mem_range_cell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
namespace GlobalTheory.FlagZ.Univ
theorem _root_.solution (ι : Type) [Fintype ι] (N : ℕ) (y : Fl ι N) :
    ∃ w : ι → Equiv.Perm (Fin N), y ∈ cellOpen ι N w := by
  obtain ⟨w, hw⟩ := GlobalTheory.FlagZ.exists_mem_range_cell ι (ι × Fin (N + 1)) N Prod.fst Prod.snd y
  exact ⟨w, (mem_cellOpen ι N).2 hw⟩
end GlobalTheory.FlagZ.Univ
