-- Prove2me | Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
-- name    : Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:46.41367+00:00
-- url     : https://prove2.me/theorems/8c166593-cc78-5552-9fe0-70ceae623618
-- title:
--   First Coefficient Bound Holds
-- statement:
--   Definitions and structural lemmas for First Coefficient Bound Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WindowSums/AnnihilatorPolynomials/FirstCoefficientBoundHolds.lean

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.WindowSums
open PowerSeries
namespace AnnihilatorQuotientResidues
variable {O : Type} [CommRing O]
variable [IsDomain O] [IsDiscreteValuationRing O]
end AnnihilatorQuotientResidues
end Formalism.WindowSums


