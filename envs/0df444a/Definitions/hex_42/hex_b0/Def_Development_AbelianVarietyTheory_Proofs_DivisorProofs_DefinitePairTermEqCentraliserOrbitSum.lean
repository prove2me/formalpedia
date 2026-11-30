-- Prove2me | Definitions.hex_42.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairTermEqCentraliserOrbitSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairTermEqCentraliserOrbitSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:31:05.067224+00:00
-- url     : https://prove2.me/theorems/42b0ab1b-8ca6-5b55-86f7-62c552cae958
-- title:
--   Definite Pair Term Eq Centraliser Orbit Sum
-- statement:
--   Definitions and structural lemmas for Definite Pair Term Eq Centraliser Orbit Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefinitePairTermEqCentraliserOrbitSum.lean

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_b9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatZeroFromResolutionAndGaga
import Theorems.hex_3b.hex_6b.Thm_GlobalTheory_LKDef_DFormPos_sim_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory.LKDef.TermPair
end GlobalTheory.LKDef.TermPair
namespace GlobalTheory.LKDef.TermPair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
theorem cent_le_grp (P : DPair G) : P.cent ≤ GlobalTheory.LKCx.grp G P.β := fun y hy =>
  ⟨hy.2, DFormPos.sim_pos p G (DForm.ofDPair P) y.1 y.2 hy.2⟩
end GlobalTheory.LKDef.TermPair
namespace GlobalTheory.LKDef.TermPair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
end GlobalTheory.LKDef.TermPair
namespace GlobalTheory.LKDef.TermPair
end GlobalTheory.LKDef.TermPair


