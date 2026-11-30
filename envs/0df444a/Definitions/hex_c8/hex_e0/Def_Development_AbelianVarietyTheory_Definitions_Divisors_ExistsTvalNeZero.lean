-- Prove2me | Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTvalNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:18:56.608133+00:00
-- url     : https://prove2.me/theorems/c8e0d954-1eef-5385-99ce-bc2028b44dd6
-- title:
--   Exists Tval Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Tval Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsTvalNeZero.lean

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DefPt.Model
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl MvPolynomial GlobalTheory.DefPt
open scoped Matrix
section Adelic
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
end Adelic
section Tensor
variable {T : Type} [Fintype T] [DecidableEq T] {N : T → ℕ} {n : ℕ}
end Tensor
end GlobalTheory.DefPt.Model
end


