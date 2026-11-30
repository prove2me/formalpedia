-- Prove2me | solution 1 for GlobalTheory.EX.szRow_sizesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:08:19.692123+00:00
-- url     : https://prove2.me/submissions/1b39f238-6a2b-47fa-9680-c3b930538dcc

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Definitions.hex_c1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowRankSizesStatement
import Definitions.hex_33.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeKRelStatement
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCondQdPdeStatement
import Definitions.hex_e4.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLaRhoBotStatement
import Definitions.hex_ca.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeEtaStatement
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeNodesStatement
import Definitions.hex_38.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceSizeLstarStatement
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeDelStatement
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeWSizeBmSizeXppStatement
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSizeGSizeWordsStatement
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowElevenLeSplitBound
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7c.hex_e0.Thm_GlobalTheory_EX_HostVal_eps_div_le_ez
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le
import Theorems.hex_e7.hex_c1.Thm_GlobalTheory_EX_HostVal_split_tie
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_02.hex_78.Thm_GlobalTheory_T_explicitChoice_sizeEta
import Theorems.hex_e6.hex_88.Thm_GlobalTheory_T_explicitChoice_sizeLstar
import Theorems.hex_56.hex_bf.Thm_GlobalTheory_T_explicitChoice_sizeNodes
import Theorems.hex_21.hex_21.Thm_GlobalTheory_T_sizes_sizeCond_sizeQD_sizePde
import Theorems.hex_1b.hex_0c.Thm_GlobalTheory_T_sizes_sizeDel
import Theorems.hex_73.hex_c5.Thm_GlobalTheory_T_sizes_sizeG_sizeWords
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_T_sizes_sizeKRel
import Theorems.hex_8e.hex_f0.Thm_GlobalTheory_T_sizes_sizeLa_sizeRho_sizeBot
import Theorems.hex_83.hex_70.Thm_GlobalTheory_T_sizes_sizeN_sizeM_sizeK_sizeT_sizeTT_sizeDe2_sizeLw
import Theorems.hex_b9.hex_da.Thm_GlobalTheory_T_sizes_sizeW_sizeBm_sizeXpp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
namespace GlobalTheory.EX
private theorem szRow_eleven_le_splitBound : SzRow (fun _ D _ => 11 ≤ D.host.splitBound) := by
  intro eps heps _ C _
  refine ⟨0, fun cD _ => ⟨0, fun ch _ => ⟨(11 : ℝ) ^ (eps / C.P.Cpde / 5)⁻¹, ?_⟩⟩⟩
  intro D L hε hx hV
  have hH := hV.host
  have hC : (0 : ℝ) < C.P.Cpde := lt_of_lt_of_le one_pos hH.one_le
  have ha : 0 < eps / C.P.Cpde / 5 := by positivity
  have h1 : (11 : ℝ) ≤ L.sc.x ^ (eps / C.P.Cpde / 5) := by
    have h2 := Real.rpow_le_rpow (by positivity) hx ha.le
    rwa [Real.rpow_inv_rpow (by norm_num) ha.ne'] at h2
  have h3 : L.sc.x ^ (eps / C.P.Cpde / 5) ≤ L.sc.x ^ (L.sc.ez / 5) := by
    refine Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le ?_
    have := hH.eps_div_le_ez
    rw [hε] at this
    linarith
  have h4 : 11 ≤ ⌊L.sc.x ^ (L.sc.ez / 5)⌋₊ := Nat.le_floor (by exact_mod_cast h1.trans h3)
  exact h4.trans hH.split_tie
end GlobalTheory.EX
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution : SzRow (fun _ _ L => SizesAt L) := by
  have h := ((((((((((GlobalTheory.T.sizes_sizeN_sizeM_sizeK_sizeT_sizeTT_sizeDe2_sizeLw.and GlobalTheory.T.sizes_sizeKRel).and GlobalTheory.T.sizes_sizeCond_sizeQD_sizePde).and GlobalTheory.T.sizes_sizeLa_sizeRho_sizeBot).and GlobalTheory.T.explicitChoice_sizeEta).and
    GlobalTheory.T.explicitChoice_sizeNodes).and GlobalTheory.T.explicitChoice_sizeLstar).and GlobalTheory.T.sizes_sizeDel).and GlobalTheory.T.sizes_sizeW_sizeBm_sizeXpp).and GlobalTheory.T.sizes_sizeG_sizeWords).and
    szRow_eleven_le_splitBound)
  refine h.imp ?_
  rintro C cD ch D L - - ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hM, hK, hT, hTT, hDe, hLw⟩, hKR⟩, hCo, hQD, hP⟩, hLa, hRho, hBot⟩, hEta⟩,
    hNo⟩, hLs⟩, hDel⟩, hW, hBm, hX⟩, hG, hWo⟩, h11⟩
  exact ⟨hN, hM, hK, hKR, hT, hCo, hQD, hTT, hLa, hRho, hBot, hDe, hLw, hEta, hNo, hLs, hDel, hW, hBm, hX, hG,
    hP, hWo, h11⟩
end GlobalTheory.EX
