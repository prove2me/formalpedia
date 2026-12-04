-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.DU.prWv_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:53:14.381573+00:00
-- url     : https://prove2.me/submissions/8a712ec5-7d56-4992-bdf2-6a17c9b2bba5

import Definitions.hex_84.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepCut
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Theorems.hex_d3.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_DU_hadd_l
import Theorems.hex_d2.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_DU_hsmul_l
import Theorems.hex_cb.hex_70.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_DU_hswap
import Theorems.hex_85.hex_b6.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_DU_prWv_of
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
noncomputable section
namespace DU
variable {k r : ℕ}
private theorem herm_Hpk_self_eq_neg_Tz (z : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) z z = -((Tz k r z : ℝ) : ℂ) := by
  have h := hswap (k := k) (r := r) z z
  apply Complex.ext
  · simp [Tz]
  · have h2 := congrArg Complex.im h
    simp only [Complex.conj_im] at h2
    simp
    linarith
end DU
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
end

set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.DU
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.DU
theorem _root_.solution {z y : Fin (2 * r + k + 1) → ℂ} (hT : 0 < Tz k r z) (hy : inWb k r y) :
    herm (Hpk k r) (SSn.prWv k r z y) z = 0 := by
  have hT0 : (Tz k r z : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [prWv_of hy, hadd_l, hsmul_l, herm_Hpk_self_eq_neg_Tz]
  have h1 : herm (Hpk k r) y z / (Tz k r z : ℂ) * -(Tz k r z : ℂ) = -herm (Hpk k r) y z := by
    rw [div_mul_eq_mul_div, mul_neg, neg_div, mul_div_assoc, div_self hT0, mul_one]
  rw [h1]
  ring
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.DU
