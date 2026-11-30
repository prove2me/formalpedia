-- Prove2me | Definitions.hex_9a.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergy
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergy
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:19.769387+00:00
-- url     : https://prove2.me/theorems/9a8d56dc-c8ae-59dc-8d2a-76576197ea1f
-- title:
--   PChart Energy
-- statement:
--   Definitions and structural lemmas for PChart Energy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean

import Mathlib
import Definitions.hex_ff.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergy
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace ChartEnergyCongruence
variable {n : Type*} [Fintype n] [DecidableEq n]
end ChartEnergyCongruence
end
end GroundTheory.Heights₂.Heights


