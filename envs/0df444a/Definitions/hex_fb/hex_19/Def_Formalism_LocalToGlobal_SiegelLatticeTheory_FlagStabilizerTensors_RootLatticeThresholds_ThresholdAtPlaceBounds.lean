-- Prove2me | Definitions.hex_fb.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdAtPlaceBounds
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdAtPlaceBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:26:18.500152+00:00
-- url     : https://prove2.me/theorems/fb19eaeb-66ef-550c-a1a7-a07b281503f7
-- title:
--   Threshold At Place Bounds
-- statement:
--   Definitions and structural lemmas for Threshold At Place Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThresholdAtPlaceBounds.lean

import Mathlib
import Definitions.hex_3e.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThresholdBounds
import Definitions.hex_1d.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_SpectralTiesReal
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt
namespace Formalism.L2.SG.Pf.ThresholdAtPlaceBounds
variable {D : D7}
end Formalism.L2.SG.Pf.ThresholdAtPlaceBounds


