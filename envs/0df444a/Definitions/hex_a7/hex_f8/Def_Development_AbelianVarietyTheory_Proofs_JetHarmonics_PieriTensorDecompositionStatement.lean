-- Prove2me | Definitions.hex_a7.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecompositionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:03.505056+00:00
-- url     : https://prove2.me/theorems/a7f8ecdf-09e0-5726-bd30-395e0b0311df
-- title:
--   Pieri Tensor Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Pieri Tensor Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PieriTensorDecompositionStatement.lean

import Mathlib
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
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


