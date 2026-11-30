-- Prove2me | Definitions.hex_42.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SymmetricDistance_SymDistOf
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SymmetricDistance_SymDistOf
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:31:51.094026+00:00
-- url     : https://prove2.me/theorems/4214f82d-a3e6-414e-95eb-9588377e0e9c
-- title:
--   Sym Dist Of
-- statement:
--   Definitions and structural lemmas for Sym Dist Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SymmetricDistance/SymDistOf.lean

import Definitions.hex_49.hex_7f.Def_Formalism_PeriodIntegrals_SymDist
import Definitions.hex_75.hex_4d.Def_Formalism_PeriodIntegrals_ExpTri
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace PI.SymDistWork
open Formalism.REAL
variable {n : ℕ}
end PI.SymDistWork
end


