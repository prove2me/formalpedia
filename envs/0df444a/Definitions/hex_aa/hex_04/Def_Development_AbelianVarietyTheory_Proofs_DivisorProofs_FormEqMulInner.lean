-- Prove2me | Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormEqMulInner
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:50:03.36914+00:00
-- url     : https://prove2.me/theorems/aa04d9f6-74c5-5a29-ab78-1f71c6cc6c3a
-- title:
--   Form Eq Mul Inner
-- statement:
--   Definitions and structural lemmas for Form Eq Mul Inner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormEqMulInner.lean

import Mathlib
import Definitions.hex_0b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqConstMulProdInnerOfSlotwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.ConjLiftUnique
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
end GlobalTheory.ConjLiftUnique


