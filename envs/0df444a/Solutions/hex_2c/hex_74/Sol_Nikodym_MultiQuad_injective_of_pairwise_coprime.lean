-- Prove2me | solution 1 for Nikodym.MultiQuad.injective_of_pairwise_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:00:06.881767+00:00
-- url     : https://prove2.me/submissions/cd03a6ca-9052-496e-b581-82423c4d14d3

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j)
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) : Function.Injective r := by
  intro j k hjk
  by_contra hne
  have h := hcop j k hne
  rw [hjk, Nat.coprime_self] at h
  exact absurd (hr1 k) (by omega)
end Nikodym.MultiQuad
