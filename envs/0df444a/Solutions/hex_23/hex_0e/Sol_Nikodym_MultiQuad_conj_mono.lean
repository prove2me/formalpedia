-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:01:25.835273+00:00
-- url     : https://prove2.me/submissions/dc86b699-0539-4d6d-a141-0824b2818b7c

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_01.hex_ec.Thm_Nikodym_MultiQuad_mono_eq_prod_gen
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) (S : Finset (Fin m)) :
    conj r ε (mono r S) = (sgn ε S : Order r) * mono r S := by
  simp only [mono_eq_prod_gen, map_prod, conj_gen]
  rw [prod_mul_distrib, ← Int.cast_prod]
  rfl
end Nikodym.MultiQuad
