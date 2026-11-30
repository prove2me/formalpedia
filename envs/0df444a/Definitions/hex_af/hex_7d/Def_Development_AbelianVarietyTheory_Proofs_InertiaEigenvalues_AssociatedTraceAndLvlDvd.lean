-- Prove2me | Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:52.745897+00:00
-- url     : https://prove2.me/theorems/af7d96e8-c873-5247-8329-fe88dfbb1554
-- title:
--   Associated Trace And Lvl Dvd
-- statement:
--   Definitions and structural lemmas for Associated Trace And Lvl Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AssociatedTraceAndLvlDvd.lean

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
namespace GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CycFr.TraceOnePlusX
namespace GlobalTheory.CycFr
open TraceOnePlusX
end GlobalTheory.CycFr


