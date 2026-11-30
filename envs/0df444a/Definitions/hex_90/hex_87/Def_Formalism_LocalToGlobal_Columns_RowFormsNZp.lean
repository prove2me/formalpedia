-- Prove2me | Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
-- name    : Formalism_LocalToGlobal_Columns_RowFormsNZp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:49:01.026346+00:00
-- url     : https://prove2.me/theorems/908776f2-943c-4ea5-88ce-7ea0b1c611a2
-- title:
--   Row Forms NZp
-- statement:
--   Definitions and structural lemmas for Row Forms NZp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZp.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.Col
open Matrix
variable (R : Type) [CommRing R] {n : ℕ}
def pM (s : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => if i = s j then 1 else 0
theorem pM_apply (s : Equiv.Perm (Fin n)) (i j : Fin n) : pM R s i j = if i = s j then 1 else 0 := rfl
theorem pM_one : pM R (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  rw [pM_apply, Matrix.one_apply, Equiv.Perm.one_apply]
theorem pM_mul (s t : Equiv.Perm (Fin n)) : pM R (s * t) = pM R s * pM R t := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (t j)]
  · rw [pM_apply, pM_apply, pM_apply, if_pos rfl, mul_one, Equiv.Perm.mul_apply]
  · intro b _ hb
    rw [pM_apply R t, if_neg hb, mul_zero]
  · simp
def permGL : Equiv.Perm (Fin n) →* GL (Fin n) R where
  toFun s := ⟨pM R s, pM R s⁻¹, by rw [← pM_mul, mul_inv_cancel, pM_one], by rw [← pM_mul, inv_mul_cancel, pM_one]⟩
  map_one' := Units.ext (pM_one R)
  map_mul' s t := Units.ext (pM_mul R s t)
end Formalism.L2.Col


