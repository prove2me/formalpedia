-- Prove2me | solution 1 for Nikodym.MultiQuad.linearIndependent_sqrt_prod_int
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:35:20.216223+00:00
-- url     : https://prove2.me/submissions/71a8a60a-ba44-4df5-bf2a-d249de5b39f6

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Theorems.hex_86.hex_14.Thm_Nikodym_MultiQuad_linearIndependent_sqrt_prod

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution
    (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) :
    LinearIndependent ℤ (fun S : Finset (Fin m) => Real.sqrt (∏ j ∈ S, (r j : ℝ))) :=
  (linearIndependent_sqrt_prod hr1 hsq hcop).restrict_scalars' ℤ
end Nikodym.MultiQuad
