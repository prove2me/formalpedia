-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_GsFr_omW__ne_f3ea659a4e58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:58:41.614695+00:00
-- url     : https://prove2.me/submissions/e4d2a4c6-488b-4ab8-b131-321c2c3aa3b3

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_e1.hex_62.Thm_PI_UnitaryGroupMassFormula_GsFr_key_pr
import Theorems.hex_26.hex_70.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_LL
import Theorems.hex_cc.hex_6e.Thm_PI_UnitaryGroupMassFormula_GsFr_xcofL_self
import Theorems.hex_d4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_cancel
import Theorems.hex_6a.hex_04.Thm_PI_UnitaryGroupMassFormula_GsFr_xi_hermitian_cofactor_det
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_32.hex_40.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_xcofL_esI


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {y : B.Mat k r}
    (hy : y ∈ B.GV k r) (hG : 0 < Gf k r z z' y) : omW' k r z z' y ≠ 0 := by
  intro h0
  have key := key_pr hz' (ginv_xcofL_esI z z' hy) h0
  have hs : herm (Hpk k r) (y⁻¹ *ᵥ xcofL k r z z' y) (y⁻¹ *ᵥ xcofL k r z z' y) =
      herm (Hpk k r) (xcofL k r z z' y) (xcofL k r z z' y) := by
    rw [← Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hy, ginv_cancel hy]
  rw [hs, xcofL_self hz, xi_hermitian_cofactor_det hy, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, adj_LL,
    star_star] at key
  have hG' : 0 < Complex.normSq (Zhat k r z z' y).det -
      Tz k r z * Tz k r z' * Complex.normSq ((Zhat k r z z' y).submatrix Fin.castSucc Fin.castSucc).det := hG
  set a := ((Zhat k r z z' y).submatrix Fin.castSucc Fin.castSucc).det
  set d := (Zhat k r z z' y).det
  simp only [Complex.star_def] at key
  have e : ((Complex.normSq a * Tz k r z' * Tz k r z : ℝ) : ℂ) = ((Complex.normSq d : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    linear_combination key
  have e' := Complex.ofReal_injective e
  linarith [e', show Tz k r z * Tz k r z' * Complex.normSq a = Complex.normSq a * Tz k r z' * Tz k r z by ring]
end PI.UnitaryGroupMassFormula.GsFr
