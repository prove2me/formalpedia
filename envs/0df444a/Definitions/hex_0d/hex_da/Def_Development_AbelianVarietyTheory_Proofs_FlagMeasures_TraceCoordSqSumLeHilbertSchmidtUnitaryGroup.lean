-- Prove2me | Definitions.hex_0d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCoordSqSumLeHilbertSchmidtUnitaryGroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCoordSqSumLeHilbertSchmidtUnitaryGroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:57:17.385056+00:00
-- url     : https://prove2.me/theorems/0ddae198-5e74-526c-91a8-09e982625462
-- title:
--   Trace Coord Sq Sum Le Hilbert Schmidt Unitary Group
-- statement:
--   Definitions and structural lemmas for Trace Coord Sq Sum Le Hilbert Schmidt Unitary Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TraceCoordSqSumLeHilbertSchmidtUnitaryGroup.lean

import Mathlib
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
namespace GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool}
end GlobalTheory.NilCov


