-- Prove2me | solution 1 for GlobalTheory.T.exists_poly_entries_conj_left_right_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:24:35.787899+00:00
-- url     : https://prove2.me/submissions/c50f95e1-366a-49ca-b547-cd150f47baf6

import Mathlib
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
import Definitions.hex_5a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMulStatement
import Theorems.hex_82.hex_f9.Thm_GlobalTheory_PolyEntryMul_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (a b : Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ), ∃ Q : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ, Q.totalDegree ≤ P.totalDegree ∧ ∀ g : Matrix (Fin n) (Fin n) ℂ, MvPolynomial.eval (Sum.elim (fun z : Fin n × Fin n => (a * g * b) z.1 z.2) (fun z : Fin n × Fin n => star ((a * g * b) z.1 z.2))) P = MvPolynomial.eval (Sum.elim (fun z : Fin n × Fin n => (g) z.1 z.2) (fun z : Fin n × Fin n => star ((g) z.1 z.2))) Q := by
  first | exact @GlobalTheory.PolyEntryMul.main | exact GlobalTheory.PolyEntryMul.main | (intros; apply GlobalTheory.PolyEntryMul.main <;> assumption)
end _root_.GlobalTheory.T
