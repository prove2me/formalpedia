-- Prove2me | Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary
-- name    : FaginSpectra_Binary
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:46.476631+00:00
-- url     : https://prove2.me/theorems/4b0c962d-ee88-5006-baf6-d0b86447275e
-- title:
--   Words, binary representation of positive integers, $\mathrm{len}$, the alphabet $\{0,1,\#\}$ and $S'$
-- statement:
--   A word over a finite alphabet $\alpha$ is a list of letters. The alphabet $\{0,1\}$ is `Bool` (`false` is the digit 0) and $\Sigma=\{0,1,\#\}$ is `Sym3`. A positive integer $n$ is always written in binary without leading zeros, most significant digit first (`binRep n`); $\mathrm{len}(n)$ is the length of that word. A set $X$ of positive integers is the language `numLang X` of the binary representations of its members. For a set $S$ of positive integers, $S'=\{\mathrm{len}(n):n\in S\}$ (`lenSet S`).
--
--   **Formalization Note** The page defines $S'$ 'for each set S of words'; Theorem 14, its only use, applies it to sets of positive integers (reading recorded on that theorem).
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, S′ (Section 6, PDF 20), pp. 49, 52, 61 (PDF 8, 11, 20)

import Mathlib

set_option autoImplicit false

/-!
# Words, binary representation of positive integers, `S′` (Fagin 1974, Sections 3, 4, 6)

R. Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, SIAM-AMS
Proc. 7 (1974): p. 49 (PDF 8: words, `len`, binary representation), p. 52 (PDF 11: the
alphabet `Σ = {0, 1, #}`), p. 61 (PDF 20: `S′`).

Conventions.
* A word over a finite alphabet `α` is a `List α`; a language is a `Set (List α)`.
* The alphabet `{0, 1}` is `Bool` (`false` is the digit `0`, `true` the digit `1`).
* A positive integer is always written in binary without leading zeros, most significant digit
  first (`binRep`); a set `X` of positive integers is the language `numLang X ⊆ {0,1}*`.
-/

namespace FaginSpectra

/-- The alphabet `Σ = {0, 1, #}` of Section 4 (p. 52). -/
inductive Sym3
  | zero
  | one
  | hash
  deriving DecidableEq

instance : Fintype Sym3 :=
  ⟨{Sym3.zero, Sym3.one, Sym3.hash}, fun x => by cases x <;> simp⟩

/-- A binary digit as a letter of `{0, 1, #}`. -/
def Sym3.ofBool (b : Bool) : Sym3 := if b then Sym3.one else Sym3.zero

/-- The binary representation of a positive integer (p. 49): no leading zeros, most significant
digit first (`binRep 6 = [1, 1, 0]`). -/
def binRep (n : ℕ+) : List Bool := (Nat.bits (n : ℕ)).reverse

/-- `len(n)`: the length of the binary representation of the positive integer `n` (p. 49). -/
def len (n : ℕ+) : ℕ := (binRep n).length

/-- A set of positive integers as a language over `{0, 1}` (p. 49): the binary representations
of its members. -/
def numLang (X : Set ℕ+) : Set (List Bool) := binRep '' X

/-- The binary representation of a positive integer, as a word over `{0, 1, #}`. -/
def binRep3 (n : ℕ+) : List Sym3 := (binRep n).map Sym3.ofBool

/-- `S′ = {len(n) : n ∈ S}` (p. 61) for a set `S` of positive integers; `len(n) ≥ 1`, so `S′` is
again a set of positive integers. -/
def lenSet (S : Set ℕ+) : Set ℕ+ := {m | ∃ n ∈ S, (m : ℕ) = len n}

end FaginSpectra


