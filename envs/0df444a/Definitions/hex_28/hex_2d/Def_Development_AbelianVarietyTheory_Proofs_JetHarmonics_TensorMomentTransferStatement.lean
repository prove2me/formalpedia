-- Prove2me | Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransferStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransferStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:29:43.204006+00:00
-- url     : https://prove2.me/theorems/282de180-a122-5f3d-a561-b4e57783d80c
-- title:
--   Tensor Moment Transfer Statement
-- statement:
--   Definitions and structural lemmas for Tensor Moment Transfer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentTransferStatement.lean

import Mathlib
import Definitions.hex_76.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentTransfer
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


