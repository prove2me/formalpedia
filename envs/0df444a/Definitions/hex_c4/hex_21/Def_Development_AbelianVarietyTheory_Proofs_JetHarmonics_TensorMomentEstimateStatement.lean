-- Prove2me | Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimateStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:02:46.198362+00:00
-- url     : https://prove2.me/theorems/c42163e1-02c3-4e35-be06-409f696fda5a
-- title:
--   Tensor Moment Estimate Statement
-- statement:
--   Definitions and structural lemmas for Tensor Moment Estimate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorMomentEstimateStatement.lean

import Mathlib
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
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


