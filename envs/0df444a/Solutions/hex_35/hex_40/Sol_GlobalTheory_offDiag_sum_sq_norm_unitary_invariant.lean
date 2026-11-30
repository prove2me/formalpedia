-- Prove2me | solution 1 for GlobalTheory.offDiag_sum_sq_norm_unitary_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:26:24.252469+00:00
-- url     : https://prove2.me/submissions/149877d7-2541-4686-9a5a-966908dbe496

import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalBlockSumSqNormBlockUnitaryInvariant
import Theorems.hex_b6.hex_4d.Thm_GlobalTheory_OffDiagUnitary_comm_Pm
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_OffDiagUnitary_comm_Qm
import Theorems.hex_e9.hex_ef.Thm_GlobalTheory_OffDiagUnitary_sum_sq_norm_eq_trace
import Theorems.hex_3f.hex_d6.Thm_GlobalTheory_OffDiagUnitary_trace_unitary_conj
import Theorems.hex_d6.hex_aa.Thm_GlobalTheory_OffDiagUnitary_off_sum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory.OffDiagUnitary
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a b g : Matrix (Fin n) (Fin n) ℂ), aᴴ * a = 1 → a * Jm ε = Jm ε * a → bᴴ * b = 1 → b * Jm ε = Jm ε * b → ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(a * g * b) z.1.1 z.1.2‖ ^ 2 = ∑ z : {z : Fin n × Fin n // ε z.1 = true ∧ ε z.2 = false}, ‖(g) z.1.1 z.1.2‖ ^ 2 := by
  intro n ε a b g ha haJ hb hbJ
  rw [off_sum_eq, off_sum_eq]
  have e : Pm ε * (a * g * b) * Qm ε = a * (Pm ε * g * Qm ε) * b := by
    calc Pm ε * (a * g * b) * Qm ε = (Pm ε * a) * g * (b * Qm ε) := by simp only [Matrix.mul_assoc]
      _ = (a * Pm ε) * g * (Qm ε * b) := by rw [comm_Pm haJ, comm_Qm hbJ]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e]
  apply Complex.ofReal_injective
  rw [sum_sq_norm_eq_trace, sum_sq_norm_eq_trace, trace_unitary_conj _ _ _ ha hb]
end GlobalTheory
