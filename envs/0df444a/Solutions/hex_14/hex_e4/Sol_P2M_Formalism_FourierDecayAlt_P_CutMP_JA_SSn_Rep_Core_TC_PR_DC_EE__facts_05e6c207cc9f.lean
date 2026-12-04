-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_EE__facts_05e6c207cc9f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:00.594928+00:00
-- url     : https://prove2.me/submissions/fd017168-e513-4ff0-a656-167d9a5ce846

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Theorems.hex_5b.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_inverse_boost_first_orthogonal
import Theorems.hex_6b.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_inverse_boost_first_unit_norm
import Theorems.hex_ce.hex_07.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_herm_of
import Theorems.hex_fe.hex_37.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_self
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_50.hex_f1.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_self
import Theorems.hex_90.hex_af.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_jV
import Theorems.hex_63.hex_16.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_inWb_jV
import Theorems.hex_40.hex_6c.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_wbPart_jV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
theorem _root_.solution (hk : 1 ≤ k) (hz' : inWb k r z') (hT' : 0 < Tz k r z') :
    inWb k r (EE' k r z') ∧ herm (Hpk k r) (EE' k r z') z' = 0 ∧ herm (Hpk k r) (EE' k r z') (EE' k r z') = 1 := by
  have hb := SettingConstruction.herm_self k r z' hz'
  refine ⟨inWb_jV _, ?_, ?_⟩
  · rw [EE', herm_of (inWb_jV _) hz', wbPart_jV]
    exact inverse_boost_first_orthogonal hk hT' hb
  · rw [EE', herm_jV]
    exact inverse_boost_first_unit_norm hk hT' hb
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
