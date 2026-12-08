-- Prove2me | Definitions.hex_1a.hex_0f.Def_AHU_Models_RAMLanguage
-- name    : AHU_Models_RAMLanguage
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:52:52.608258+00:00
-- url     : https://prove2.me/theorems/1a0f7d34-130d-5e22-b2cb-d39925509601
-- title:
--   RAM programs as language acceptors, and programs without multiplications or divisions
-- statement:
--   The symbols of an alphabet are represented by the integers $1,2,\dots,k$. An input string $s=a_1a_2\cdots a_n$ is placed on the input tape with $a_i$ in the $i$-th square and the endmarker $0$ in the $(n+1)$-st square. The string $s$ is **accepted** by a RAM program $P$ if $P$ reads all of $s$ and the endmarker, writes a $1$ in the first square of the output tape, and halts. The **language accepted by $P$** is the set of accepted input strings. A RAM program **uses no multiplications or divisions** if none of its instructions is MULT or DIV.
--
--   **Formalization Note** Strings are lists over `Fin k`, the symbol $a$ standing for the integer $a+1$. "Reads all of $s$ and the endmarker" is: when the machine halts, no input square is left unread.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §1.2, pp. 8–9; Theorem 1.3, p. 31

import Mathlib
import Definitions.hex_29.hex_5c.Def_AHU_Models_RAM

/-!
RAM programs as language acceptors (Aho, Hopcroft & Ullman 1974, §1.2, pp. 8–9) and the
syntactic condition "the RAM program uses no multiplications or divisions" of Theorem 1.3
(p. 31).

An alphabet is `{1, …, k}` (p. 8: "the symbols of an alphabet can be represented by the integers
1, 2, …, k"); a string over it is a `List (Fin k)`, the symbol `a : Fin k` standing for the
integer `a + 1`.
-/

namespace AHU.Models

namespace RAM

/-- The program uses no multiplications or divisions: no instruction of `P` is a `MULT` or a
`DIV` instruction. -/
def NoMultDiv (P : Program) : Prop :=
  ∀ ins ∈ P, (∀ a, ins ≠ .mult a) ∧ (∀ a, ins ≠ .div a)

/-- The input tape for a string `s = a₁ ⋯ aₙ` over the alphabet `{1, …, k}` (p. 8): `aᵢ` in
square `i` (the symbol `a : Fin k` is the integer `a + 1`), and the endmarker `0` in square
`n + 1`. -/
def inputTape {k : ℕ} (w : List (Fin k)) : List ℤ :=
  w.map (fun a => ((a : ℕ) : ℤ) + 1) ++ [0]

/-- `P` accepts the string `w` (p. 9): `P` reads all of `w` and the endmarker (no input square
is left unread), writes a `1` in the first square of the output tape, and halts. -/
def Accepts (P : Program) {k : ℕ} (w : List (Fin k)) : Prop :=
  ∃ t s, HaltsAt (step P) (init (inputTape w)) t s ∧ s.input = [] ∧ s.out.head? = some 1

/-- The language accepted by `P` (p. 9): the set of accepted input strings. -/
def language (P : Program) (k : ℕ) : Language (Fin k) :=
  {w | Accepts P w}

end RAM

end AHU.Models


