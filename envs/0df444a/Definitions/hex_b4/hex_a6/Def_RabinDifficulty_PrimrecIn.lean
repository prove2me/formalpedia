-- Prove2me | Definitions.hex_b4.hex_a6.Def_RabinDifficulty_PrimrecIn
-- name    : RabinDifficulty_PrimrecIn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:27.560114+00:00
-- url     : https://prove2.me/theorems/b4a68ca6-4ff5-5277-901b-a5f051f36d7f
-- title:
--   Functions primitive recursive in a function $h$
-- statement:
--   A function $f:\mathbb N\to\mathbb N$ is **primitive recursive in** $h$ if it is obtained from $h$, the zero and successor functions and the projections by finitely many compositions and primitive recursions (the notion used in Theorem 3, p. 10).
--
--   **Formalization Note** `PrimrecIn h` is the inductive closure of the generators of Mathlib's `Nat.Primrec` (zero, successor, the two components of `Nat.unpair`, pairing, composition, primitive recursion on `Nat.pair`-coded arguments) plus the clause `PrimrecIn h h`. Without that clause it is `Nat.Primrec` verbatim; the module proves that every `Nat.Primrec` function is primitive recursive in every `h`.
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Theorem 3, p. 10 (PDF 13)

import Mathlib

/-!
# Functions primitive recursive in a function `h`

Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Theorem 3, p. 10 (PDF 13): "a computable function f
… primitive recursive in h". A function is primitive recursive in `h` when it is obtained from
`h` and the initial functions by composition and primitive recursion.

`PrimrecIn h` is the inductive closure of the generators of Mathlib's `Nat.Primrec` (zero,
successor, the two projections of `Nat.unpair`, pairing, composition and primitive recursion on
`Nat.pair`-coded arguments) together with the oracle `h`; without the `oracle` clause it is
`Nat.Primrec` verbatim. Every `Nat.Primrec` function is primitive recursive in every `h`, and
`h` itself is.
-/

namespace RabinDifficulty

/-- `PrimrecIn h f`: `f` is primitive recursive in `h`. -/
inductive PrimrecIn (h : ℕ → ℕ) : (ℕ → ℕ) → Prop
  | oracle : PrimrecIn h h
  | zero : PrimrecIn h fun _ => 0
  | succ : PrimrecIn h Nat.succ
  | left : PrimrecIn h fun n => n.unpair.1
  | right : PrimrecIn h fun n => n.unpair.2
  | pair {f g : ℕ → ℕ} : PrimrecIn h f → PrimrecIn h g →
      PrimrecIn h fun n => Nat.pair (f n) (g n)
  | comp {f g : ℕ → ℕ} : PrimrecIn h f → PrimrecIn h g → PrimrecIn h fun n => f (g n)
  | prec {f g : ℕ → ℕ} : PrimrecIn h f → PrimrecIn h g →
      PrimrecIn h (Nat.unpaired fun z n =>
        n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH)

/-- Sanity check: every primitive recursive function is primitive recursive in every `h`. -/
theorem PrimrecIn.of_primrec {h f : ℕ → ℕ} (hf : Nat.Primrec f) : PrimrecIn h f := by
  induction hf with
  | zero => exact PrimrecIn.zero
  | succ => exact PrimrecIn.succ
  | left => exact PrimrecIn.left
  | right => exact PrimrecIn.right
  | pair _ _ ihf ihg => exact PrimrecIn.pair ihf ihg
  | comp _ _ ihf ihg => exact PrimrecIn.comp ihf ihg
  | prec _ _ ihf ihg => exact PrimrecIn.prec ihf ihg

end RabinDifficulty


