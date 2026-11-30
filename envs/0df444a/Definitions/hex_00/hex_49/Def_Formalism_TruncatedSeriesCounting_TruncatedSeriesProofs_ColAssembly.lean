-- Prove2me | Definitions.hex_00.hex_49.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
-- name    : Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColAssembly
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:47:42.785894+00:00
-- url     : https://prove2.me/theorems/00494681-caa7-4c24-a1fc-0c21dd97809a
-- title:
--   Col Assembly
-- statement:
--   Definitions and structural lemmas for Col Assembly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/ColAssembly.lean

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
namespace ColAsm
open Formalism.WachCohomologyFacts.PLenBound
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
end ColAsm
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains


