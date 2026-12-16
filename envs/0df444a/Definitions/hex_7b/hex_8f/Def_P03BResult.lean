-- Prove2me | Definitions.hex_7b.hex_8f.Def_P03BResult
-- name    : P03BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:59:31.330918+00:00
-- url     : https://prove2.me/theorems/7b8f57fb-6ffa-593f-8972-a2535e809939
-- title:
--   Layered high-order binary decision diagrams
-- statement:
--   State labels are attached to reachable numeric prefixes; the next state depends only on the current state, layer and bit. Width bounds count distinct reachable states at each layer.
-- source:
--   P03, 6 December 2026, high-order interval selector, 13:27 UTC.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Order.Monotone.Basic

namespace OrderedPieces
open Finset
/-- A layered OBDD on n bits. A k-bit prefix p designates a reachable state.
Reading the next bit and the final output must depend only on that state. -/
def Reads {S : Type} (n : ℕ) (f : ℕ → Bool) (state : ℕ → ℕ → S) :=
  ∃ (next : ℕ → S → Fin 2 → S) (out : S → Bool),
    (∀ k, k < n → ∀ p, p < 2^k → ∀ b : Fin 2,
        next k (state k p) b = state (k+1) (p*2+b.val)) ∧
    ∀ p, p < 2^n → out (state n p) = f p

def Width {S : Type} [DecidableEq S] (n W : ℕ) (state : ℕ → ℕ → S) :=
    ∀ k, k ≤ n → ((range (2^k)).image (state k)).card ≤ W

abbrev Combined {q : ℕ} (W : Fin q → ℕ) := ℕ ⊕ (Σ i, Fin (W i))

/-- A monotone segment index is a partition into consecutive intervals.
Widths W count states, not edges. Input numbers are read most significant bit first. -/
def Composition (n q : ℕ) := ∀ (W : Fin q → ℕ) (owner : ℕ → Fin q)
    (f : Fin q → ℕ → Bool), Monotone owner →
    (∀ i, ∃ s : ℕ → ℕ → Fin (W i), Reads n (f i) s) →
    ∃ state : ℕ → ℕ → Combined W,
      Reads n (fun x => f (owner x) x) state ∧ Width n (q-1 + ∑ i, W i) state
end OrderedPieces


