-- Prove2me | Definitions.hex_af.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsClosedEmbeddingOrthogonalUnitaryRealPlace
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsClosedEmbeddingOrthogonalUnitaryRealPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:05:45.568331+00:00
-- url     : https://prove2.me/theorems/af2d77cb-66c7-5c59-b87b-a5479ebe90b2
-- title:
--   Exists Closed Embedding Orthogonal Unitary Real Place
-- statement:
--   Definitions and structural lemmas for Exists Closed Embedding Orthogonal Unitary Real Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsClosedEmbeddingOrthogonalUnitaryRealPlace.lean

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualOfAnisotropicOrthogonal
import Definitions.hex_b8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryOrthogonalEmbeddingStabilizerStatement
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
namespace GlobalTheory.StabUnfold
end GlobalTheory.StabUnfold


