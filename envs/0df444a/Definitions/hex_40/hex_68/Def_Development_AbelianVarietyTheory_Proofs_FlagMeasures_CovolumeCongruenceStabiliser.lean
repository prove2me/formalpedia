-- Prove2me | Definitions.hex_40.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeCongruenceStabiliser
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:23:12.552173+00:00
-- url     : https://prove2.me/theorems/4068b21d-9c4f-4c36-9e90-b1edaec01c26
-- title:
--   Covolume Congruence Stabiliser
-- statement:
--   Definitions and structural lemmas for Covolume Congruence Stabiliser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeCongruenceStabiliser.lean

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizerStatement
import Definitions.hex_6e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRootStatement
import Definitions.hex_1b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBoundStatement
import Definitions.hex_86.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
namespace GlobalTheory.LoopV.Cov
open MeasureTheory Pointwise
end GlobalTheory.LoopV.Cov


