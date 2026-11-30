-- Prove2me | Definitions.hex_79.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixUnitOpUpperBlockLeviEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixUnitOpUpperBlockLeviEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:18:34.9223+00:00
-- url     : https://prove2.me/theorems/79ea01c4-3c64-5b1d-ae40-c12249042e9a
-- title:
--   Matrix Unit Op Upper Block Levi Eq Zero
-- statement:
--   Definitions and structural lemmas for Matrix Unit Op Upper Block Levi Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixUnitOpUpperBlockLeviEqZero.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
namespace GlobalTheory.LeviGA
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
end GlobalTheory.LeviGA


