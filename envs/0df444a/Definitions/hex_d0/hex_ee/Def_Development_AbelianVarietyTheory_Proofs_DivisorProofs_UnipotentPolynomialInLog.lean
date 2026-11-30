-- Prove2me | Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:20.561009+00:00
-- url     : https://prove2.me/theorems/d0eee2fb-cb0e-4d70-9a8a-bd18ac5f448c
-- title:
--   Unipotent Polynomial In Log
-- statement:
--   Definitions and structural lemmas for Unipotent Polynomial In Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentPolynomialInLog.lean

import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeriesStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.UnipotentLog
noncomputable def lg (d : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ j ∈ Finset.range d, ((-1 : ℚ) ^ j / ((j : ℚ) + 1)) • X ^ (j + 1)
end GlobalTheory.UnipotentLog


