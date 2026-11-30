-- Prove2me | Definitions.hex_f9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusTangentMemSpecialUnitaryLieDiagonal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusTangentMemSpecialUnitaryLieDiagonal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:52:17.48989+00:00
-- url     : https://prove2.me/theorems/f96865b4-7f55-48d7-9a35-652f58f5cb82
-- title:
--   Torus Tangent Mem Special Unitary Lie Diagonal
-- statement:
--   Definitions and structural lemmas for Torus Tangent Mem Special Unitary Lie Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusTangentMemSpecialUnitaryLieDiagonal.lean

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
namespace GlobalTheory.TorusFrame
open Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.TorusFrame
namespace GlobalTheory.TorusFrame
open Complex
open scoped ComplexConjugate
end GlobalTheory.TorusFrame


