-- Prove2me | Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
-- name    : Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:01.640542+00:00
-- url     : https://prove2.me/theorems/23575ed9-bd43-5ca1-9068-344d805e52f1
-- title:
--   Amp Rel At Pt
-- statement:
--   Definitions and structural lemmas for Amp Rel At Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AmpRelAtPt.lean

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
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
namespace PI.AmpRelAtPt
open Formalism.QuantumDeterminants Formalism.MainNotions.S
end PI.AmpRelAtPt


