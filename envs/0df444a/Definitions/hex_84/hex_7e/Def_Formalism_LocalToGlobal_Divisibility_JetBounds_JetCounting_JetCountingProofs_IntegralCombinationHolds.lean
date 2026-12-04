-- Prove2me | Definitions.hex_84.hex_7e.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_IntegralCombinationHolds
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_JetCountingProofs_IntegralCombinationHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:43:52.767463+00:00
-- url     : https://prove2.me/theorems/847eab2f-2ee5-566e-8b7a-e0749443e911
-- title:
--   Integral Combination Holds
-- statement:
--   Definitions and structural lemmas for Integral Combination Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/JetCountingProofs/IntegralCombinationHolds.lean

import Definitions.hex_f1.hex_a3.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_PlaceSeriesJetsOneLetterOrbits
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_0e.hex_1e.Thm_Formalism_L2_Th1_Top_frameExistsH
import Theorems.hex_d7.hex_05.Thm_Formalism_L2_Th1_Top_kappa_integral
import Theorems.hex_55.hex_54.Thm_Formalism_L2_Th1_Top_ltNormExists
import Theorems.hex_90.hex_9d.Thm_Formalism_L2_Th1_Top_uniformGaussModels_fact_variant
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace Formalism.L2.DIV.C
open Formalism.L2.DIV Formalism.DworkPowerSeriesWeights
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cm4)
open Formalism.L2.Th1.Top (kappa_integral ltNormExists uniformGaussModels_fact_variant frameExistsH)
end Formalism.L2.DIV.C


