-- Prove2me | Definitions.hex_f5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSumDecomposition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:05:50.14988+00:00
-- url     : https://prove2.me/theorems/f514c86a-28a3-5ac4-bed5-409f40cba9c7
-- title:
--   Bessel Sum Decomposition
-- statement:
--   Definitions and structural lemmas for Bessel Sum Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BesselSumDecomposition.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_3e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.KapBes
variable {k r : ℕ}
end GlobalTheory.KapBes


