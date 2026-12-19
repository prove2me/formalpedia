-- Prove2me | Definitions.hex_fd.hex_fe.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
-- name    : CompanionTheory_AutomorphicTheory_BesselWaveGrids_EndpointDifferentTypesThreshold
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T23:50:44.012805+00:00
-- url     : https://prove2.me/theorems/fdfe50d4-b715-5e65-bbd9-d5cca4227152
-- title:
--   Endpoint Different Types Threshold
-- statement:
--   Definitions and structural lemmas for Endpoint Different Types Threshold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/EndpointDifferentTypesThreshold.lean

import Definitions.hex_c3.hex_32.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_NormalFormTopDomination
import Definitions.hex_86.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_UpdateEqUMinus
import Definitions.hex_51.hex_23.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_LimStepsOf
import Definitions.hex_50.hex_6f.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SmoothCoefficientBessel
import Theorems.hex_10.hex_7b.Thm_CompanionTheory_LimBd_Main_zuckDualT_of_zuckDual
import Theorems.hex_68.hex_93.Thm_CompanionTheory_LimBd_Main_zuckT_of_zuck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.WaveGrid
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBPEq
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT zuckT_of_zuck zuckDualT_of_zuckDual)
end CompanionTheory.WaveGrid


