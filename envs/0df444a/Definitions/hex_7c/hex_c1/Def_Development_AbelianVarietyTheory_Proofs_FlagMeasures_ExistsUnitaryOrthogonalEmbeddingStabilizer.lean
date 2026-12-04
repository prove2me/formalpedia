-- Prove2me | Definitions.hex_7c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryOrthogonalEmbeddingStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryOrthogonalEmbeddingStabilizer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:34:41.384165+00:00
-- url     : https://prove2.me/theorems/7cc1b010-a010-5a6d-b437-9f73bcdd8579
-- title:
--   Exists Unitary Orthogonal Embedding Stabilizer
-- statement:
--   Definitions and structural lemmas for Exists Unitary Orthogonal Embedding Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryOrthogonalEmbeddingStabilizer.lean

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
namespace GlobalTheory.StabRing
open Formalism.UG
end GlobalTheory.StabRing


