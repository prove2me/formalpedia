-- Prove2me | Definitions.hex_29.hex_9d.Def_FaginSpectra_REAL
-- name    : FaginSpectra_REAL
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:48.066354+00:00
-- url     : https://prove2.me/theorems/299df6d1-f4e6-5267-b07e-0f6712ce20c3
-- title:
--   The language REAL over $\{0,1,2,\#\}$
-- statement:
--   $\mathrm{REAL}=\{a_1\#a_2\#\cdots\#a_{2r}: r\in\mathbb Z^+;\ a_i\in\{0,1,2\}^*;\ \mathrm{len}(a_i)=\mathrm{len}(a_j)\text{ for all }i,j;\ \exists b\in\{0,1\}^*\text{ with }\mathrm{len}(b)=\mathrm{len}(a_i)\text{ such that for each odd }i\text{ some }k\text{ has the }k\text{th letters of }b\text{ and }a_i\text{ equal}\}$.
--
--   **Formalization Note** The strings are indexed from 0, so the paper's odd $i$ are the even indices; letters of $\{0,1,2\}$ are `Fin 3`, letters of $b$ are `Bool`.
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, REAL (Section 10, PDF 30), p. 71 (PDF 30)

import Mathlib

set_option autoImplicit false

/-!
# The set REAL (Fagin 1974, p. 71, PDF 30)

`REAL = {a₁ # a₂ # ⋯ # a_{2r} : r ∈ ℤ⁺; aᵢ ∈ {0, 1, 2}* for each i; len(aᵢ) = len(aⱼ) for each
i, j; and there exists b in {0, 1}* such that len(b) = len(aᵢ) for each i, and such that for each
odd i there exists k such that the kth member of the string b and the kth member of the string
aᵢ are the same}`, a language over `{0, 1, 2, #}`.

Encoding: `aᵢ` is indexed from `0` (`a (⟨i - 1, _⟩)` is the paper's `aᵢ`), so the paper's odd
`i` are the even indices `i - 1`; letters of `{0, 1, 2}` are `Fin 3`, letters of `b ∈ {0, 1}*`
are `Bool` (`false = 0`, `true = 1`).
-/

namespace FaginSpectra

/-- The alphabet `{0, 1, 2, #}`. -/
inductive Sym4
  | digit (d : Fin 3)
  | hash
  deriving DecidableEq

instance : Finite Sym4 :=
  Finite.of_injective (fun x : Sym4 => match x with
    | Sym4.digit d => (some d : Option (Fin 3))
    | Sym4.hash => none) (by
      intro a b h
      cases a <;> cases b <;> simp_all)

/-- A binary digit as a letter of `{0, 1, 2}`. -/
def bitDigit (b : Bool) : Fin 3 := if b then 1 else 0

/-- REAL (p. 71). -/
def REAL : Set (List Sym4) :=
  {w | ∃ (r : ℕ) (a : Fin (2 * r) → List (Fin 3)) (L : ℕ), 0 < r ∧ (∀ i, (a i).length = L) ∧
    w = List.intercalate [Sym4.hash] (List.ofFn fun i => (a i).map Sym4.digit) ∧
    ∃ b : List Bool, b.length = L ∧
      ∀ i : Fin (2 * r), i.val % 2 = 0 → ∃ k < L, bitDigit (b.getD k false) = (a i).getD k 0}

end FaginSpectra


