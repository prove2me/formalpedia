-- Prove2me | Definitions.hex_3e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonUnit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:38.483155+00:00
-- url     : https://prove2.me/theorems/3e8b123e-3a47-56df-be96-8090bece886f
-- title:
--   Determinant Frame Comparison Unit
-- statement:
--   Definitions and structural lemmas for Determinant Frame Comparison Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantFrameComparisonUnit.lean

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_75.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOfPadic
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_8f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixOfIntertwinerStatement
import Definitions.hex_de.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixCompositionUniqueStatement
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusTwistedFrameStatement
import Definitions.hex_9f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramePsiCoordinatesPadicStatement
import Definitions.hex_4f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameTransitionPsiMatrixStatement
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantFrameComparisonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


