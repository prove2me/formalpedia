-- Prove2me | Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:18:48.475252+00:00
-- url     : https://prove2.me/theorems/23c42b73-054c-4cc3-b933-31080ec021cb
-- title:
--   Determinant Expansion Bound
-- statement:
--   Definitions and structural lemmas for Determinant Expansion Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
namespace GlobalTheory.MixedDiscriminant
variable {n : ℕ}
noncomputable def dsum {J : Type} [Fintype J] (π : J → Equiv.Perm (Fin n))
    (c : J → Fin n → Fin n → Fin n → ℂ) : ℂ :=
  ∑ s : Equiv.Perm (Fin n), ∑ t : Equiv.Perm (Fin n),
    (((Equiv.Perm.sign s * Equiv.Perm.sign t : ℤˣ) : ℤ) : ℂ) * ∑ j, ∏ k, c j k (s k) (t (π j k))
end GlobalTheory.MixedDiscriminant


