-- Prove2me | solution 1 for GlobalTheory.T.exists_hermitian_log_unitaryBlockDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:45:54.644309+00:00
-- url     : https://prove2.me/submissions/297829a4-8bf8-41e2-926a-8d9ad86b65c6

import Mathlib
import Definitions.hex_74.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonal
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_66.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonalStatement
import Theorems.hex_75.hex_e0.Thm_GlobalTheory_CartanInt_UnitLog_exists_unitlog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (k : UpqT p q), k ∈ Kc p q → ∃ H : Mat p q, Hᴴ = H ∧ IsKC H ∧ (∀ a b, ‖H a b‖ ≤ Real.pi) ∧ UpqT.mat k = NormedSpace.exp (Complex.I • H) := by
  first | exact @GlobalTheory.CartanInt.UnitLog.exists_unitlog | exact GlobalTheory.CartanInt.UnitLog.exists_unitlog | (intros; apply GlobalTheory.CartanInt.UnitLog.exists_unitlog <;> assumption)
end _root_.GlobalTheory.T
