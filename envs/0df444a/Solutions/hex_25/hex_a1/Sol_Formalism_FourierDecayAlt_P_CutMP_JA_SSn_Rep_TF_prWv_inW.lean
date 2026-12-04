-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF.prWv_inW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:27:29.498341+00:00
-- url     : https://prove2.me/submissions/e318beca-d326-4e8c-9c9a-b60491f3f5bb

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Definitions.hex_a7.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_TypeNormMeas_TC
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Theorems.hex_ac.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_herm_alt
import Theorems.hex_2a.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_blockProjection_mem_block
import Theorems.hex_75.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_inWb_add
import Theorems.hex_a4.hex_1c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_inWb_smul
import Theorems.hex_12.hex_c2.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_add
import Theorems.hex_b9.hex_52.Thm_Formalism_FourierDecayAlt_P5_HerB_inWb_smul
import Theorems.hex_03.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_inWb_smul
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6f.hex_7a.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_add
import Theorems.hex_30.hex_55.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_inWb_smul
import Theorems.hex_ad.hex_fb.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_add
import Theorems.hex_ed.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_smul
import Theorems.hex_8e.hex_2a.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_add_left__13aa38a1a87a
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) (y : Fin (2 * r + k + 1) → ℂ) :
    InW k r z (SSn.prWv k r z y) := by
  refine ⟨inWb_add (blockProjection_mem_block y) (inWb_smul _ hz), ?_⟩
  unfold SSn.prWv
  rw [P.Qx8.herm_add_left', P.Qx8.herm_smul_left', herm_alt]
  have : ((Tz k r z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  push_cast
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.TF
