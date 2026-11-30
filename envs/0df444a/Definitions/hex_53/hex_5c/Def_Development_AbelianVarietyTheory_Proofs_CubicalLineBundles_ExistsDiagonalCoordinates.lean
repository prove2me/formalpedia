-- Prove2me | Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDiagonalCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDiagonalCoordinates
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:04:59.399826+00:00
-- url     : https://prove2.me/theorems/535ce1ca-b4ec-4574-8609-77a8456b54d7
-- title:
--   Exists Diagonal Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Diagonal Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDiagonalCoordinates.lean

import Mathlib
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
namespace GlobalTheory.CM.TenExp
section Tensor
variable {O M : Type} [CommRing O] [Algebra O ℂ] [AddCommGroup M] [Module O M]
end Tensor
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.CM.TenExp


