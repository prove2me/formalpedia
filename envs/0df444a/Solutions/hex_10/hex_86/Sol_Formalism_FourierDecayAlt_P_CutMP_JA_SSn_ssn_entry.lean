-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.ssn_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:27:18.106272+00:00
-- url     : https://prove2.me/submissions/1d9c4867-d081-471b-ab24-280da26bef08

import Definitions.hex_d0.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddOp
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Theorems.hex_5a.hex_1a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_cjD_phR
import Theorems.hex_da.hex_82.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_algebraMap_eq_multiplierPair
import Theorems.hex_08.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_zero
import Theorems.hex_c3.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_alg
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_2d.hex_4b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_extD
import Theorems.hex_e0.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_mul
import Theorems.hex_c8.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_zero
import Theorems.hex_b7.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_Drb
import Theorems.hex_87.hex_94.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_Dri
import Theorems.hex_94.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_scalar_mul_fnP
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_zero
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_d1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_zero
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_0c.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_zero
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open scoped ComplexConjugate Matrix
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn
theorem _root_.solution {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (l : ℕ)
    (ρ π : M.Ty P) :
    (L.Drb * L.Dri * SS P (DQ P) l) ρ π = (DQ P).fnP (ssnB P l ρ π) (cjD P (ssnB P l ρ π)) := by
  rw [rep_Drb hL.2.2.2.2.1, rep_Dri hL.2.2.2.1, scalar_mul_fnP, Matrix.scalar_apply, Matrix.diagonal_mul]
  unfold SS ssnB
  rw [Matrix.of_apply]
  split_ifs with h
  · rw [algebraMap_eq_multiplierPair, multiplierPair_mul]
    congr 1
    · exact mul_comm _ _
    · apply extD P; intro q
      have e1 : evD P q ((∏ i, (DQ P).x (M.vc i)) * ∏ i, (DQ P).inv ((DQ P).x (M.vcb i))) =
          conj (evD P q (phR P)) := by
        rw [← evD_cjD, cjD_phR P]; rfl
      rw [map_mul] at e1
      rw [evD_cjD, map_mul, map_mul, map_mul, evD_alg, evD_alg, e1, map_mul, mul_comm]
  · rw [mul_zero, cjD_zero, multiplierPair_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn
