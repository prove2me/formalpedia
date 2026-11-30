-- Prove2me | Definitions.hex_84.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeightedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeightedStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:55:45.215763+00:00
-- url     : https://prove2.me/theorems/8401a8b1-ca09-597d-a703-cbb1e9cc9821
-- title:
--   Tensor Moment Weighted Statement
-- statement:
--   Definitions and structural lemmas for Tensor Moment Weighted Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentWeightedStatement.lean

import Mathlib
import Definitions.hex_b3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentWeighted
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


