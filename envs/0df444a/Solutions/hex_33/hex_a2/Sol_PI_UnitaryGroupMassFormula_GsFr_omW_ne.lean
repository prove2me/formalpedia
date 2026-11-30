-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.omW_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:26.119059+00:00
-- url     : https://prove2.me/submissions/a949128f-8cef-434b-b643-c780281f8d6f

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_e1.hex_62.Thm_PI_UnitaryGroupMassFormula_GsFr_key_pr
import Theorems.hex_26.hex_70.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_LL
import Theorems.hex_74.hex_b5.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_self
import Theorems.hex_39.hex_d7.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_Hpk_xcof_eq_det_Zhat
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_c9.hex_b6.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_esI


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
    (hy : y ∈ B.GV k r) (hG : 0 < Gf k r z z' y) : omW k r z z' y ≠ 0 := by
  intro h0
  have key := key_pr hz (xcof_esI z z' y) h0
  rw [xcof_self hz' hy, herm_Hpk_xcof_eq_det_Zhat, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_self_eq, adj_LL] at key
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
