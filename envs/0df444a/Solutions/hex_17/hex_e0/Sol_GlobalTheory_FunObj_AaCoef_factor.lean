-- Prove2me | solution 1 for GlobalTheory.FunObj.AaCoef.factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:29.968624+00:00
-- url     : https://prove2.me/submissions/afb1c86a-0655-43fc-ae32-375d994a1049

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_48.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMulStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseUnipotentVolumeConjDiagonalEqStatement
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Theorems.hex_e3.hex_10.Thm_GlobalTheory_FunObj_AaCoef_invVol_diag_zpow
import Theorems.hex_d2.hex_47.Thm_GlobalTheory_FunObj_AaCoef_conjLevel_KO
import Theorems.hex_aa.hex_f1.Thm_GlobalTheory_FunObj_AaCoef_toFrame_aaElt
import Theorems.hex_d9.hex_cd.Thm_GlobalTheory_FunObj_AaCoef_rank_le_bigN
import Theorems.hex_e1.hex_29.Thm_GlobalTheory_FunObj_AaCoef_sum_abs_aaExp_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_2d.hex_da.Thm_GlobalTheory_FunObj_isUnif_unifAt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.AaCoef
open GlobalTheory.FunObj GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx
variable {D : D7}
namespace GlobalTheory.FunObj.AaCoef
theorem _root_.solution (w : Pl D.host.E) (hs : 1 ≤ (bareGrid w).s) (g : (bareGrid w).VertexGroup) {j : ℕ} (hj : j < (bareGrid w).m)
    (hg : g ((bareGrid w).m, j) = aaElt w j) : ∃ z : ℤ,
    invVol (conjLevel hs (fun _ => KO _ _) g hj) = (resCard (Kw w) : ℚ) ^ z ∧
      |z| ≤ (bigN D : ℤ) * ((D.R.m : ℤ) * ((D.R.m : ℤ) * (|FractionalIdeal.count D.host.E w D.host.AA| +
        |FractionalIdeal.count D.host.E w D.host.AAbar|))) := by
  rw [conjLevel_KO, hg, toFrame_aaElt w hs hj]
  obtain ⟨z, hz, hzb⟩ := invVol_diag_zpow (unifAt w) (isUnif_unifAt w) (aaExp w j)
  refine ⟨z, hz, hzb.trans ?_⟩
  have hc : (Fintype.card (Fin (topRank (bareGrid w) j) ⊕ Fin (D.R.m - 1 - j)) : ℤ) ≤ bigN D := by
    have h := topRank_add hs j
    have hr := rank_le_bigN w hj
    have hm : (bareGrid w).m = D.R.m := rfl
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (show topRank (bareGrid w) j + (D.R.m - 1 - j) ≤ bigN D by omega)
  exact mul_le_mul hc (sum_abs_aaExp_le w j) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
end GlobalTheory.FunObj.AaCoef
