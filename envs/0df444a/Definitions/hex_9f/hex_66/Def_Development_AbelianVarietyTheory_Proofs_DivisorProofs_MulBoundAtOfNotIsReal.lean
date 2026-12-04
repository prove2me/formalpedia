-- Prove2me | Definitions.hex_9f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtOfNotIsReal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T10:35:03.214774+00:00
-- url     : https://prove2.me/theorems/9f66a422-20b6-52ce-85ab-099199514611
-- title:
--   Mul Bound At Of Not Is Real
-- statement:
--   Definitions and structural lemmas for Mul Bound At Of Not Is Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulBoundAtOfNotIsReal.lean

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ChowHt GlobalTheory.HermTools
namespace GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
namespace Data
variable {X : Data F} {β : (F →+* ℂ) → ℝ}
end Data
end GlobalTheory.HilbertSamuel


