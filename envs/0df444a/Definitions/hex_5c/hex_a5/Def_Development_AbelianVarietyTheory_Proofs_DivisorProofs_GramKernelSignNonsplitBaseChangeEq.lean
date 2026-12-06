-- Prove2me | Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:52:46.264363+00:00
-- url     : https://prove2.me/theorems/5ca530f2-b850-5d6e-be7d-b074d02def27
-- title:
--   Gram Kernel Sign Nonsplit Base Change Eq
-- statement:
--   Definitions and structural lemmas for Gram Kernel Sign Nonsplit Base Change Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramKernelSignNonsplitBaseChangeEq.lean

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.UnitaryClasses.BaseChangeSign
section Gen
variable {L : Type} [Field L] (τ : L →+* L) {n : ℕ}
end Gen
section BC
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
end BC
section Val
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
end Val
section Main
variable {K L : Type} [Field K] [Field L] (σ : K →+* K) (τ : L →+* L) (φ : K →+* L) {n : ℕ}
end Main
end GlobalTheory.UnitaryClasses.BaseChangeSign


