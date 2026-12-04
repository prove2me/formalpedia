-- Prove2me | Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:13.08763+00:00
-- url     : https://prove2.me/theorems/84426d72-f506-5a49-8dbf-5e8ee3091dee
-- title:
--   Exists Joint Highest
-- statement:
--   Definitions and structural lemmas for Exists Joint Highest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
namespace GlobalTheory.LowIrr
def zyW (P Q R S : ℕ) : Fin (R + S) × Fin (P + Q) → Ln P Q R S :=
  fun w => (finSumFinEquiv.symm w.2, finSumFinEquiv.symm w.1)
def blockOp (P Q R S : ℕ) (i j : Fin (R + S)) : Module.End ℂ (Pol P Q R S) :=
  if ((i : ℕ) < R ↔ (j : ℕ) < R) then GlobalTheory.Capelli.rowOp ℂ (zyW P Q R S) i j else 0
end GlobalTheory.LowIrr


