-- Prove2me | Definitions.hex_60.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_OrbitRestriction
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_OrbitRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:37:15.733971+00:00
-- url     : https://prove2.me/theorems/60fa8515-b0e5-5a37-931f-8fbb520aa4e5
-- title:
--   Orbit Restriction
-- statement:
--   Definitions and structural lemmas for Orbit Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/OrbitRestriction.lean

import Definitions.hex_40.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_RestrictedJetEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace PI.OrbJet.OrbW
open Formalism.BasicNotions Formalism.MainNotions.G MvPowerSeries Finsupp PI.OrbJet PI.OrbShared
end PI.OrbJet.OrbW


