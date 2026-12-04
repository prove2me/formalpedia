-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_nuG__gq_f4752216cc0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:27.077521+00:00
-- url     : https://prove2.me/submissions/6e0b01eb-b60a-431f-aedc-509669e6a3d5

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_3d.hex_ea.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_unitH_smul
import Theorems.hex_23.hex_f6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prWv_eq
import Theorems.hex_38.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_prW_smul
import Theorems.hex_e2.hex_70.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_xcofL_gq
import Theorems.hex_18.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_embedded_inverse_mul_vec
import Theorems.hex_a5.hex_72.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_big_cell_inverse_mul_vec
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {c : Fin r → ℂ}
    (hc : ∀ a, c a ≠ 0) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ)
    (h : (μsec ζ)ᴴ * Hb k * μsec ζ = Hb k) :
    nuG' z z' (bigCell k r c (μsec ζ)) = conj (phD c) • nu0' k r z z' μsec ζ := by
  unfold nuG' omW' nu0'
  rw [xcofL_gq z z' hz hz' c, mulVec_smul, prW_smul, unitH_smul, big_cell_inverse_mul_vec z c hc hz h, prWv_eq]
  unfold NF.muZ
  rw [embedded_inverse_mul_vec z c hc hz h]
  congr 1
  unfold phD
  rw [map_div₀, Complex.conj_ofReal, Complex.star_def, Complex.norm_conj]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
