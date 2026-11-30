-- Prove2me | solution 1 for Nikodym.MultiQuad.gen_mul_mono_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:51:21.130404+00:00
-- url     : https://prove2.me/submissions/e51b6214-0e41-4d30-a816-80095d48b6de

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_01.hex_ec.Thm_Nikodym_MultiQuad_mono_eq_prod_gen

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) {j : Fin m} {S : Finset (Fin m)}
    (hj : j ∈ S) : gen r j * mono r S = (r j : Order r) * mono r (S.erase j) := by
  rw [mono_eq_prod_gen, ← mul_prod_erase _ _ hj, ← mul_assoc, ← sq, gen_sq, mono_eq_prod_gen]
end Nikodym.MultiQuad
