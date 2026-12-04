-- Prove2me | Definitions.hex_cd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromP
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:33:48.678925+00:00
-- url     : https://prove2.me/theorems/cde90bc4-3cdf-57c6-8322-5be9f2bac7f9
-- title:
--   Definite Form Stabilizer Finite Away From P
-- statement:
--   Definitions and structural lemmas for Definite Form Stabilizer Finite Away From P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteFormStabilizerFiniteAwayFromP.lean

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairValueLinear
import Definitions.hex_6b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupTestFunctionSupportBoundedDenominators
import Definitions.hex_4c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootFlatPushforwardGeoFun
import Definitions.hex_a9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishOfTrivialFlags
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDenBdd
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
noncomputable section
namespace GlobalTheory.DefStab
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.DefStab


