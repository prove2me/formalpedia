-- Prove2me | solution 1 for Montgomery.exists_fracDecomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:55:03.081068+00:00
-- url     : https://prove2.me/submissions/5b5f1736-e003-4475-8906-3a029b8281aa

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Theorems.hex_1c.hex_95.Thm_Montgomery_exists_fracDecomp_small
public import Theorems.hex_ab.hex_99.Thm_Montgomery_exists_fracDecomp_large

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hr : 3 ≤ r) {n : ℕ}
    (hD : Dense G part n (1 / (10 ^ 6 * (r : ℝ) ^ 3))) (hdiv : Divisible G part) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  rcases lt_or_ge n (10 ^ 6 * r ^ 3) with hsmall | hbig
  · exact exists_fracDecomp_small hr hD hsmall
  · exact exists_fracDecomp_large hr hD hdiv hbig
end Montgomery
