-- Prove2me | Definitions.hex_50.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetRestriction_ConstantCoeffZeroOfVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:33:58.200937+00:00
-- url     : https://prove2.me/theorems/50c68df9-4e45-4f1f-9167-e751793a1156
-- title:
--   Constant Coeff Zero Of Vanishing
-- statement:
--   Definitions and structural lemmas for Constant Coeff Zero Of Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitJetRestriction/ConstantCoeffZeroOfVanishing.lean

import Definitions.hex_e7.hex_53.Def_Formalism_PeriodIntegrals_OrbRestr
import Definitions.hex_b1.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_KillSubst
import Definitions.hex_52.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_OrbEmb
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
variable {σ τ υ R : Type*} [CommRing R]
end PI.OrbJet.OrbW


