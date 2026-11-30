-- Prove2me | Definitions.hex_20.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselSumStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:23:12.644283+00:00
-- url     : https://prove2.me/theorems/20ba39cd-c4ce-5b66-9cae-329383145964
-- title:
--   Tensor Weighted Bessel Sum Statement
-- statement:
--   Definitions and structural lemmas for Tensor Weighted Bessel Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorWeightedBesselSumStatement.lean

import Mathlib
import Definitions.hex_85.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselSum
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


