-- Prove2me | Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:24.342335+00:00
-- url     : https://prove2.me/theorems/449a2a52-0947-4dc4-b43b-936d9e6cedd4
-- title:
--   Dbar Adjoint Fibre Operator
-- statement:
--   Definitions and structural lemmas for Dbar Adjoint Fibre Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
namespace GlobalTheory.TorsionForm.FlatAcyc
section ConstAlongBase
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
end ConstAlongBase
end GlobalTheory.TorsionForm.FlatAcyc


