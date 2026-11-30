-- Prove2me | Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:26:59.597615+00:00
-- url     : https://prove2.me/theorems/87c3c270-885f-5737-940b-343bc1a7cf22
-- title:
--   Chart Ring Description Alt Holds
-- statement:
--   Definitions and structural lemmas for Chart Ring Description Alt Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ChartRingDescriptionAltHolds.lean

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace AddBlockData
variable {P : ArithVariety n} (D : AddBlockData P)
end AddBlockData
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


