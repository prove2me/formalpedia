-- Prove2me | Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:36:07.172057+00:00
-- url     : https://prove2.me/theorems/af5b72fb-ab49-514c-80da-b64db331ffea
-- title:
--   Tensor Weighted Bessel Gap Statement
-- statement:
--   Definitions and structural lemmas for Tensor Weighted Bessel Gap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorWeightedBesselGapStatement.lean

import Mathlib
import Definitions.hex_d8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorWeightedBesselGap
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


