-- Prove2me | Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
-- name    : CatalyticNC2_Rounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T07:57:57.790701+00:00
-- url     : https://prove2.me/theorems/f4443032-e48f-5bc7-82d0-c409c593377a
-- title:
--   Synchronous rounds of an explicit circuit
-- statement:
--   This file defines the synchronous simulation of a circuit that the proof of the main tradeoff theorem unrolls into slabs.
--
--   Let $C$ be an explicit fan-in-2 circuit (a list of gates) and $x$ an input string. For a round number $t\ge 0$ and a gate number $g$, the bit $\rho_t(g)$ held by gate $g$ after round $t$ is defined as follows.
--
--   1. In round $0$, an input gate reading bit $i$ holds $x_i$, a constant gate holds its constant, and every operation gate holds $0$.
--   2. In round $t+1$, input and constant gates keep the same value, and an operation gate $\mathrm{op}(f,\ell,r)$ holds
--   $$\rho_{t+1}(g)=f\bigl(\rho_t(\ell),\rho_t(r)\bigr).$$
--
--   An input gate whose index $i$ is past the end of $x$ holds $0$, and so does any gate number that is not in the gate list.
--
--   Unlike the depth-bounded value of a gate, $\rho_t(g)$ is defined for every circuit, including cyclic ones, which is what lets an algorithm run the rounds without first checking that the circuit is well formed.
--
--   **Formalization Note** The source numbers gates from $1$; here they are numbered from $0$. The conventions for out-of-range references are the source's "missing children are padded"; on a valid instance they are never used.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 8, proof of Theorem 1, paragraph "Synchronous unrolling"

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit

namespace CatalyticNC2

/-- Synchronous simulation of a circuit. `C.round x t g` is the bit held by gate
`g` after round `t`. In round 0 every input or constant gate holds its input bit
or constant and every other gate holds `false`. In round `t + 1` every input or
constant gate keeps its value and every operation gate applies its Boolean
function to the round-`t` values of its two predecessors. An input gate that
reads past the end of `x` holds `false`, and so does a gate number beyond the
end of the gate list. -/
def Circuit.round (C : Circuit) (x : List Bool) : ℕ → ℕ → Bool
  | 0, g =>
    match C[g]? with
    | some (.input i) => x.getD i false
    | some (.const b) => b
    | _ => false
  | t + 1, g =>
    match C[g]? with
    | some (.input i) => x.getD i false
    | some (.const b) => b
    | some (.op f l r) => f (Circuit.round C x t l) (Circuit.round C x t r)
    | none => false

end CatalyticNC2


