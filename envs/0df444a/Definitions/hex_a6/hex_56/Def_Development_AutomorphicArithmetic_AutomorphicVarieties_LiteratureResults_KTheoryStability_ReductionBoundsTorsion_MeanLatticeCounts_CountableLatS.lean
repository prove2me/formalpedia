-- Prove2me | Definitions.hex_a6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:37.122135+00:00
-- url     : https://prove2.me/theorems/a656ac7c-b388-59fc-a855-2415e7cdc1da
-- title:
--   Countable Lat S
-- statement:
--   Definitions and structural lemmas for Countable Lat S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MeanLatticeCounts/CountableLatS.lean

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
namespace PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
end PositivityTheory.KB.MeanLatticeAction
namespace PositivityTheory.KB
end PositivityTheory.KB


