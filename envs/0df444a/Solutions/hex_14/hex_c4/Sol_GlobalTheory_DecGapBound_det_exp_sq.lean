-- Prove2me | solution 1 for GlobalTheory.DecGapBound.det_exp_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:26:15.974868+00:00
-- url     : https://prove2.me/submissions/0613c619-1a5c-428e-9cbf-227dc9b068c8

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_e5.hex_10.Thm_Formalism_REAL_exp_signature_conj
import Theorems.hex_d7.hex_82.Thm_Formalism_REAL_matrix_exp_neg_mul_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound
namespace GlobalTheory.DecGapBound
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (h : inP ε Y) :
    (NormedSpace.exp Y).det * (NormedSpace.exp Y).det = 1 := by

  have hJY : Jm ε * Y * Jm ε = -Y := by
    rw [mul_assoc, h.2, mul_neg, ← mul_assoc, Jm_mul_self, one_mul]
  have hconj := exp_signature_conj ε Y
  rw [hJY] at hconj
  have hdetJ : (Jm ε).det * (Jm ε).det = 1 := by
    rw [← Matrix.det_mul, Jm_mul_self, Matrix.det_one]
  have h1 : (NormedSpace.exp (-Y)).det * (NormedSpace.exp Y).det = 1 := by
    rw [← Matrix.det_mul, matrix_exp_neg_mul_exp, Matrix.det_one]
  have h2 : (NormedSpace.exp (-Y)).det = (NormedSpace.exp Y).det := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul]
    linear_combination (NormedSpace.exp Y).det * hdetJ
  rw [h2] at h1
  exact h1
end GlobalTheory.DecGapBound
