-- Prove2me | Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCell
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalConjLastSimpleReflectionCell
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:16:56.88609+00:00
-- url     : https://prove2.me/theorems/49f4e0e1-12fe-5862-aa7e-4a799fb4c81c
-- title:
--   Integral Diagonal Conj Last Simple Reflection Cell
-- statement:
--   Definitions and structural lemmas for Integral Diagonal Conj Last Simple Reflection Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDiagonalConjLastSimpleReflectionCell.lean

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_0c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureUniqueSigmaCompactNormalisedCompactOpStatement
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroupStatement
import Definitions.hex_47.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureWeylCellOddUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
namespace GlobalTheory
namespace WeylCell
namespace WeylUnipotentShell
section Diag
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}
end Diag
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end WeylUnipotentShell
end WeylCell
end GlobalTheory
end


