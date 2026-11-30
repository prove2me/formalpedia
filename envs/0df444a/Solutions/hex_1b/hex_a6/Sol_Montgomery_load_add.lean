-- Prove2me | solution 1 for Montgomery.load_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:31:33.380188+00:00
-- url     : https://prove2.me/submissions/2c94bd0c-546c-4d45-bf47-bfd11587b09b

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (ψ φ : Finset V → ℝ) (p q : V) :
    load r G (ψ + φ) p q = load r G ψ p q + load r G φ p q := by
  simp [load, sum_add_distrib]
end Montgomery
