-- Prove2me | Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
-- name    : CatalyticNC2_Virtual
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T12:09:47.91159+00:00
-- url     : https://prove2.me/theorems/46c754b1-0d4f-52dc-8b8b-7c737b68f1e4
-- title:
--   Reading a virtual input through a subroutine
-- statement:
--   This file supports the uniform versions of Theorem 2. There the evaluator must read the description of a circuit that is not on its input tape but is produced by a logspace transducer. The file fixes the interface between a register program written for a *virtual* input $y$ and its simulation on the *real* input $w$.
--
--   **Symbols.** The symbol under head position $p$ of an input $y$ is an endmarker if $p=0$ or $p>|y|$, and the bit $y_{p-1}$ otherwise. Symbols are coded as $0$ for an endmarker, $1$ for the bit false and $2$ for the bit true.
--
--   **Related states.** The simulating program has the $R$ registers of the simulated one and $E+2$ extra registers. A state $\hat s$ on the real input *represents* a state $s$ on the virtual input at width $W$ if
--
--   - the first $R$ registers of $\hat s$ are those of $s$;
--   - extra register $0$ holds the virtual input head of $s$;
--   - the catalytic tape, the catalytic head and the output agree;
--   - every extra register is below $2^W$, and the real input head is at most $|w|+1$.
--
--   **Readers.** A program is a *reader* for $y$ on the real input $w$, at width $W$ and within $B$ steps, if from every state whose extra registers are below $2^W$, whose extra register $0$ holds a position $p\le|y|+1$ and whose real input head is at most $|w|+1$, it halts within $B$ steps with the code of the symbol of $y$ at $p$ in extra register $1$. It must leave unchanged the first $R$ registers, extra register $0$, the catalytic tape, the catalytic head and the output. Afterwards the extra registers are again below $2^W$ and the real input head is at most $|w|+1$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, paragraph "Minor edge cases and variants" ("provided gate descriptions are logspace-accessible in polynomial time")

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF

namespace CatalyticNC2

open CatalyticMatching.Impl

/-- Code of an input-tape symbol: `0` for an endmarker, `1` for `false`, `2` for `true`. -/
def symCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- The symbol of the input `y` under head position `p`. Positions `0` and `|y| + 1`
(and beyond) are endmarkers; position `p` with `1 ≤ p ≤ |y|` holds `y[p - 1]`. -/
def symAt (y : List Bool) (p : ℕ) : Option Bool := if p = 0 then none else y[p - 1]?

/-- A state `ŝ` of a program with `R + (E + 2)` registers running on the real input `w`
represents a state `s` of a program with `R` registers running on a virtual input:
the first `R` registers agree, register `R` holds the virtual input head, the catalytic
tape, catalytic head and output agree, the `E + 2` extra registers fit in `W` bits, and
the real input head is in range. -/
structure VRel {R E : ℕ} (w : List Bool) (W : ℕ) (s : St R) (ŝ : St (R + (E + 2))) : Prop where
  reg : ∀ r : Fin R, ŝ.reg (Fin.castAdd (E + 2) r) = s.reg r
  pos : ŝ.reg (Fin.natAdd R 0) = s.ih
  cat : ŝ.cat = s.cat
  ch : ŝ.ch = s.ch
  out : ŝ.out = s.out
  scr : ∀ j : Fin (E + 2), ŝ.reg (Fin.natAdd R j) < 2 ^ W
  ih : ŝ.ih ≤ w.length + 1

/-- `Rd` is a reader for the virtual input `y`, running on the real input `w` at register
width `W` within `B` steps. From any state whose extra registers fit in `W` bits, whose
register `R` holds a head position `p ≤ |y| + 1` and whose real input head is in range,
`Rd` halts having written `symCode (symAt y p)` to register `R + 1`. It changes none of
the first `R` registers, nor register `R`, the catalytic tape, the catalytic head or the
output; the extra registers still fit in `W` bits and the real input head is in range. -/
def ReaderOK (R E : ℕ) (Rd : Prog (R + (E + 2))) (w y : List Bool) (W B : ℕ) : Prop :=
  ∀ ŝ : St (R + (E + 2)),
    (∀ j : Fin (E + 2), ŝ.reg (Fin.natAdd R j) < 2 ^ W) →
    ŝ.reg (Fin.natAdd R 0) ≤ y.length + 1 → ŝ.ih ≤ w.length + 1 →
    Terminates w W Rd ŝ (fun ŝ' =>
      (∀ r : Fin R, ŝ'.reg (Fin.castAdd (E + 2) r) = ŝ.reg (Fin.castAdd (E + 2) r)) ∧
      ŝ'.reg (Fin.natAdd R 0) = ŝ.reg (Fin.natAdd R 0) ∧
      ŝ'.reg (Fin.natAdd R 1) = symCode (symAt y (ŝ.reg (Fin.natAdd R 0))) ∧
      (∀ j : Fin (E + 2), ŝ'.reg (Fin.natAdd R j) < 2 ^ W) ∧
      ŝ'.cat = ŝ.cat ∧ ŝ'.ch = ŝ.ch ∧ ŝ'.out = ŝ.out ∧ ŝ'.ih ≤ w.length + 1) B

end CatalyticNC2


