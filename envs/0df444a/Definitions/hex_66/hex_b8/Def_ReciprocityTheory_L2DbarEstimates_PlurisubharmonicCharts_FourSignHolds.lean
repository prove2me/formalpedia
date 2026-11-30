-- Prove2me | Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
-- name    : ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:46.45233+00:00
-- url     : https://prove2.me/theorems/66b8f0cb-ccfc-5a43-a7c5-a31b71c6c117
-- title:
--   Four Sign Holds
-- statement:
--   Definitions and structural lemmas for Four Sign Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/PlurisubharmonicCharts/FourSignHolds.lean

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_32.hex_48.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_HyPhi
import Definitions.hex_85.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxL
import Definitions.hex_1d.hex_c9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AExact
import Definitions.hex_74.hex_58.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeLoc
import Definitions.hex_b5.hex_ac.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeD
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_67.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeI
import Definitions.hex_bc.hex_97.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_Imports
import Definitions.hex_7d.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ImportsAlt
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_fe.hex_44.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_GrowSumIndicatorLe
import Definitions.hex_19.hex_b7.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourIndep
import Definitions.hex_19.hex_6a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.L2DbarEstimates.Y
section
variable (n : ℕ) (Y : Type*) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (ι : Type*) (La : Type*) [AddCommGroup La]
end
end ReciprocityTheory.L2DbarEstimates.Y


