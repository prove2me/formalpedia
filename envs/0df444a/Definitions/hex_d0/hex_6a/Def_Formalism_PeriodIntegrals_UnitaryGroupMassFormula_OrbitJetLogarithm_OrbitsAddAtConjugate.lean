-- Prove2me | Definitions.hex_d0.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_OrbitsAddAtConjugate
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_OrbitsAddAtConjugate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:41.632701+00:00
-- url     : https://prove2.me/theorems/d06ac623-7994-5eaa-965d-64041126d4b4
-- title:
--   Orbits Add At Conjugate
-- statement:
--   Definitions and structural lemmas for Orbits Add At Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetLogarithm/OrbitsAddAtConjugate.lean

import Definitions.hex_2c.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_ProdRenameExpJetSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace PI.OrbJet.AO
open MvPowerSeries Formalism.BasicNotions Formalism.MainNotions.G PI.OrbJet.OJ
variable {p : ℕ} [Fact p.Prime]
end PI.OrbJet.AO
end


