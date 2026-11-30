-- Prove2me | Definitions.hex_13.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_QuotientRank
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_QuotientRank
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:44:05.93388+00:00
-- url     : https://prove2.me/theorems/1331f444-8cb6-4b05-b0cd-d22a2b420d54
-- title:
--   Quotient Rank
-- statement:
--   Definitions and structural lemmas for Quotient Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvariantMetricIsometry/QuotientRank.lean

import Mathlib
import Definitions.hex_52.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantMetricIsometry_ColChoiceFintype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PI.IsoInvMetricW
open InnerProductSpace
end PI.IsoInvMetricW


