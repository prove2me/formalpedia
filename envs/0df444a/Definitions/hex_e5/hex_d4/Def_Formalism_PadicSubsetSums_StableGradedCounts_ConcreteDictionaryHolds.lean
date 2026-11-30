-- Prove2me | Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
-- name    : Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:11:48.999911+00:00
-- url     : https://prove2.me/theorems/e5d4c879-751c-457e-b7fe-09d21577df44
-- title:
--   Concrete Dictionary Holds
-- statement:
--   Definitions and structural lemmas for Concrete Dictionary Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ConcreteDictionaryHolds.lean

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.IrreducibleCountingLemmas.WindowSums
namespace ConcreteDictionaryLemmas
open PowerSeries
section ode
variable {R : Type*} [CommRing R] [IsAddTorsionFree R]
end ode
variable {l : ℕ} [Fact l.Prime]
end ConcreteDictionaryLemmas
open PowerSeries ConcreteDictionaryLemmas
end Formalism.IrreducibleCountingLemmas.WindowSums


