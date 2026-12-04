-- Prove2me | Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T20:37:22.614575+00:00
-- url     : https://prove2.me/theorems/26944270-1d6e-5428-91b8-4bcff6bfe46f
-- title:
--   Exists Weight Preserving Part Non Lowering Unit
-- statement:
--   Definitions and structural lemmas for Exists Weight Preserving Part Non Lowering Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightPreservingPartNonLoweringUnit.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
namespace GlobalTheory.WeightPart
variable {S ι : Type} [Ring S] [Fintype ι] {ε : ι → S} {w : ι → ℤ}
def dg (ε : ι → S) (w : ι → ℤ) (x : S) : S := ∑ a, ∑ b, if w a = w b then ε a * x * ε b else 0
end GlobalTheory.WeightPart


