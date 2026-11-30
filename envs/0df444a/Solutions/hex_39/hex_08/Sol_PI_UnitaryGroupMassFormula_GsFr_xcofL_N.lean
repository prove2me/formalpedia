-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.xcofL_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:43:33.74188+00:00
-- url     : https://prove2.me/submissions/60d799d2-b8b9-4e2c-9cf7-9a1cb4709889

import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Theorems.hex_aa.hex_9b.Thm_PI_UnitaryGroupMassFormula_GsFr_adjugate_last_entry_sum
import Theorems.hex_7e.hex_93.Thm_Formalism_FourierDecayAlt_P_C2x7_one_mem_UW
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_0c.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_one_mem_UW
import Theorems.hex_dd.hex_a5.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_of_inv
import Theorems.hex_36.hex_e2.Thm_PI_UnitaryGroupMassFormula_GsFr_mv_sum
import Theorems.hex_84.hex_e4.Thm_PI_UnitaryGroupMassFormula_GsFr_uMap_inv
import Theorems.hex_42.hex_8c.Thm_PI_UnitaryGroupMassFormula_GsFr_unitri_det
import Theorems.hex_b3.hex_e5.Thm_PI_UnitaryGroupMassFormula_GsFr_zhat_N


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
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {n n' : B.Mat k r}
    (hn : n ∈ Nset k r) (hn' : n' ∈ Nset k r) (y : B.Mat k r) :
    xcofL k r z z' (n * y * n') = n *ᵥ xcofL k r z z' y := by
  have Nc := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have hF' := Formalism.FourierDecayAlt.P.unipotent_map_frame k r z' hz'
  have hF := Formalism.FourierDecayAlt.P.unipotent_map_frame k r z hz
  have hS : n ∈ Sset k r z := ⟨1, one_mem_UW z, n, hn, (one_mul _).symm⟩
  have hSi' : n'⁻¹ ∈ Sset k r z' := ⟨1, one_mem_UW z', n'⁻¹, Nc.inv_mem n' hn', (one_mul _).symm⟩
  have hS' : n' ∈ Sset k r z' := ⟨1, one_mem_UW z', n', hn', (one_mul _).symm⟩
  have hV := (hF.1 n hS).2.1
  have hU' := (hF'.1 n' hS').2.1
  have hW' := (hF'.1 n'⁻¹ hSi').2.1
  have hVU := (uMap_inv hz hn).1
  have hdU : ((C2.uMap k r z n⁻¹)ᴴ).det = 1 := by
    rw [Matrix.det_conjTranspose]
    have : (C2.uMap k r z n⁻¹).det * (C2.uMap k r z n).det = 1 := by
      rw [← Matrix.det_mul, (uMap_inv hz hn).2, Matrix.det_one]
    rw [unitri_det hV, mul_one] at this
    rw [this, star_one]
  have hadjU : ((C2.uMap k r z n⁻¹)ᴴ).adjugate = (C2.uMap k r z n)ᴴ :=
    adj_of_inv hdU (by rw [← Matrix.conjTranspose_mul, hVU, Matrix.conjTranspose_one])
  have hW : (C2.uMap k r z' n').adjugate = C2.uMap k r z' n'⁻¹ := adj_of_inv (unitri_det hU') (uMap_inv hz' hn').1
  have hadj : (Zhat k r z z' (n * y * n')).adjugate =
      (C2.uMap k r z' n').adjugate * ((Zhat k r z z' y).adjugate * (C2.uMap k r z n)ᴴ) := by
    rw [zhat_N hz hz' hn hn' y, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjU]
  have hfr : ∀ e, n *ᵥ fvec k r z e = ∑ a, C2.uMap k r z n a e • fvec k r z a := (hF.1 n hS).1
  unfold xcofL
  simp only [adjugate_last_entry_sum hW hW' hadj, star_sum, star_mul', star_star]
  rw [mv_sum]
  simp only [mulVec_smul, hfr, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
end PI.UnitaryGroupMassFormula.GsFr
