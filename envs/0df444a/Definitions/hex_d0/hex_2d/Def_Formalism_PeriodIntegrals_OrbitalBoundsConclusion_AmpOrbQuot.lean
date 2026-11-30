-- Prove2me | Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
-- name    : Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:30.168602+00:00
-- url     : https://prove2.me/theorems/d02d6c07-47ed-52e3-aae6-fb7b20748a03
-- title:
--   Amp Orb Quot
-- statement:
--   Definitions and structural lemmas for Amp Orb Quot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpOrbQuot.lean

import Definitions.hex_05.hex_80.Def_Formalism_PeriodIntegrals_AmpOrbQ
import Definitions.hex_40.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_ContinuousAtInvOfDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Measure
open scoped ENNReal
noncomputable section
namespace PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
end PI.AmpOrbQuot


