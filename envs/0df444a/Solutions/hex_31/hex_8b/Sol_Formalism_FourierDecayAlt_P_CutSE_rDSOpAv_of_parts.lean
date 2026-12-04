-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDSOpAv_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:27:40.453903+00:00
-- url     : https://prove2.me/submissions/7524d347-47f8-45ad-9877-216e1dcb0eb4

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_ab.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAAll
import Definitions.hex_64.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatPolyOK
import Definitions.hex_5d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDCCLower
import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Theorems.hex_57.hex_c7.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_dMul_loc
import Theorems.hex_87.hex_e9.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdE_hG
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hP : RDSPolyProp) (hG : RDSAGrp) (hR : RDSARad) (hLoc : RDSALoc) : RDSOpAv := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD _ _ hz hz' hπ hπ' _ Y _ _ _ _
  subst hz hz' hπ hπ'
  obtain ⟨hPl, -, hL, -⟩ := hD
  obtain ⟨Θ, Θv, hpa, ⟨o, κ, hpo⟩, hca, hc, hres⟩ := hG Wp Wq P D hPl (Y + 1)
  refine ⟨Θv, hP P.k P.r Wp Wq D o κ Θv hpo hc, ?_⟩
  intro J hJ Φ hΦ x hx
  have e := congrFun (congrFun (hR Wp Wq P D.z D.z' D.π D.π' X L hL (Y + 1) Φ).2 x.1) x.2
  refine ((hres J hJ x hx).2).trans (Eq.trans ?_ e.symm)
  obtain ⟨hc1, hg1, hG1⟩ := hx
  exact (rds_dMul_loc hLoc (Y + 1) _ _ x.2
    (fun c' hc' => (hΦ (c', x.2) ⟨hc', hg1, hG1⟩).symm) x.1 hc1).2
end Formalism.FourierDecayAlt.P.CutSE
