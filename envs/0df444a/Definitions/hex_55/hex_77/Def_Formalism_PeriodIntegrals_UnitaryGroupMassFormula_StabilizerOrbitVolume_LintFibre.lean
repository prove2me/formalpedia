-- Prove2me | Definitions.hex_55.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LintFibre
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LintFibre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:18.590008+00:00
-- url     : https://prove2.me/theorems/5577887e-6ab3-4a88-857c-0a76f8e0197c
-- title:
--   Lint Fibre
-- statement:
--   Definitions and structural lemmas for Lint Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LintFibre.lean

import Mathlib
import Definitions.hex_e8.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbs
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
section Abs2
variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
  [MulAction G Y]
end Abs2
end PI.VolStabSW


