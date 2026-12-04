-- Prove2me | Definitions.hex_17.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardOneVariableExistsWittLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LazardOneVariableExistsWittLift
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:47:19.763156+00:00
-- url     : https://prove2.me/theorems/178eac38-c4d5-557d-a95b-fd5aa20ae739
-- title:
--   Lazard One Variable Exists Witt Lift
-- statement:
--   Definitions and structural lemmas for Lazard One Variable Exists Witt Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LazardOneVariableExistsWittLift.lean

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
namespace GlobalTheory.LazardOne
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
end GlobalTheory.LazardOne


