-- Prove2me | Definitions.hex_00.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffMap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffMap
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:43:42.151168+00:00
-- url     : https://prove2.me/theorems/005337c3-74b0-5ec6-b0ee-b266a8088aab
-- title:
--   Mem SGIff Map
-- statement:
--   Definitions and structural lemmas for Mem SGIff Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/MemSGIffMap.lean

import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3 MassDataIdxRed
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {A B : Type} [CommRing A] [CommRing B] {r k : ℕ}
end MassDataIdxStIm


