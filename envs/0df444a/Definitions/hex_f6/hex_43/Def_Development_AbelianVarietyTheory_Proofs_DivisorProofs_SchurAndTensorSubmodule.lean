-- Prove2me | Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurAndTensorSubmodule
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:14:16.705056+00:00
-- url     : https://prove2.me/theorems/f643a757-3854-450c-ab86-c261063c5dc9
-- title:
--   Schur And Tensor Submodule
-- statement:
--   Definitions and structural lemmas for Schur And Tensor Submodule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurAndTensorSubmodule.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
namespace GlobalTheory.IrrTensor
section General
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} (A : ι → Module.End ℂ V)
variable {W : Type} [AddCommGroup W] [Module ℂ W]
end General
variable {p q : ℕ}
end GlobalTheory.IrrTensor


