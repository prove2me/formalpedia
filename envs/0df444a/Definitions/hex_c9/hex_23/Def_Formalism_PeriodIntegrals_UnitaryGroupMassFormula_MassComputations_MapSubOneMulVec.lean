-- Prove2me | Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:24:39.071049+00:00
-- url     : https://prove2.me/theorems/c923c5fc-f9f6-5675-afb2-a806a1d83fd8
-- title:
--   Map Sub One Mul Vec
-- statement:
--   Definitions and structural lemmas for Map Sub One Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean

import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix
namespace MassDataMassesW.NRatW
section Gen
variable {E S : Type} [Field E] [CommRing S] (ψ : E →+* S) {n r : ℕ}
end Gen
end MassDataMassesW.NRatW


