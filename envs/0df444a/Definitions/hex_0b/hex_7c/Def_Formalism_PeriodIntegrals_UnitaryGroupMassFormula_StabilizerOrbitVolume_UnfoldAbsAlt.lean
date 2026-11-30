-- Prove2me | Definitions.hex_0b.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbsAlt
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbsAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:51:00.794515+00:00
-- url     : https://prove2.me/theorems/0b7c1e4f-8ae1-5199-ae0d-f122509f03d1
-- title:
--   Unfold Abs Alt
-- statement:
--   Definitions and structural lemmas for Unfold Abs Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/UnfoldAbsAlt.lean

import Mathlib
import Definitions.hex_55.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LintFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabSW
open MeasureTheory Set
open scoped ENNReal Pointwise
section Abs3
variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
  [MulAction G Y] [MeasurableSpace Y]
end Abs3
end PI.VolStabSW


