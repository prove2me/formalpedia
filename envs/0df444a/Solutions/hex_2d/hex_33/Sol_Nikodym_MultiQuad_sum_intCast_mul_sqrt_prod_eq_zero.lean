-- Prove2me | solution 1 for Nikodym.MultiQuad.sum_intCast_mul_sqrt_prod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:39.492066+00:00
-- url     : https://prove2.me/submissions/77b8eb9c-b2da-4fd7-92ce-e78391c57205

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_3e.hex_11.Thm_Nikodym_MultiQuad_linearIndependent_sqrt_prod_int

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (c : Finset (Fin m) → ℤ)
    (hc : ∑ S, (c S : ℝ) * Real.sqrt (∏ j ∈ S, (r j : ℝ)) = 0) : c = 0 := by
  have h := Fintype.linearIndependent_iff.1 (linearIndependent_sqrt_prod_int hr1 hsq hcop) c
    (by simpa [zsmul_eq_mul] using hc)
  funext S
  exact h S
end Nikodym.MultiQuad
