-- Prove2me | Definitions.hex_0f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleTensorInvariantSubspace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:32:01.457466+00:00
-- url     : https://prove2.me/theorems/0f71597a-3639-5786-9f29-9b1c09d7b0c6
-- title:
--   Irreducible Tensor Invariant Subspace
-- statement:
--   Definitions and structural lemmas for Irreducible Tensor Invariant Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleTensorInvariantSubspace.lean

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TensSpanIrr
open GlobalTheory.RealLift GlobalTheory.KFixIrr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.TensSpanIrr
end


