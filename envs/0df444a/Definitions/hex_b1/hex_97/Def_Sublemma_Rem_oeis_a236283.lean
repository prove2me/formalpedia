-- Prove2me | Definitions.hex_b1.hex_97.Def_Sublemma_Rem_oeis_a236283
-- name    : Sublemma_Rem_oeis_a236283
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:59.594556+00:00
-- url     : https://prove2.me/theorems/b1974c7b-00ba-5032-931d-94a4c48fd86c
-- title:
--   Helpers for oeis:a236283
-- statement:
--   Lean definitions for A236283: The number of orbits of triples of {1,2,...,n} under the action of the dihedral group of order 2n..
--
--   Source: https://oeis.org/A236283
-- source:
--   https://oeis.org/A236283

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The symmetries of the regular n-gon with vertices `ZMod n`: `r i` is the rotation x ↦ x + i,
`sr i` the reflection x ↦ -i - x. -/
def act (n : ℕ) : DihedralGroup n → ZMod n → ZMod n
  | .r i, x => x + i
  | .sr i, x => -i - x

instance (n : ℕ) : MulAction (DihedralGroup n) (ZMod n) where
  smul := act n
  one_smul x := show act n (DihedralGroup.r 0) x = x by simp [act]
  mul_smul g h x := show act n (g * h) x = act n g (act n h x) by
    cases g <;> cases h <;> simp only [act, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring

/-- A236283(n): the number of orbits of 3-tuples of vertices of the n-gon under the dihedral group of order 2n. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (DihedralGroup n) (Fin 3 → ZMod n))

end Problem


