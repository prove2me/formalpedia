-- Prove2me | Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
-- name    : CatalyticNC2_Uniform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T12:09:32.798794+00:00
-- url     : https://prove2.me/theorems/461c5ef6-9804-5f1c-ad8d-3a0ff85ce97a
-- title:
--   Logspace transducers and logspace-uniform circuits of bounded depth
-- statement:
--   This file states what it means for a language to be decided by logspace-uniform circuits of a given depth, in the form needed for the uniform versions of Theorem 2.
--
--   Write $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   **Logspace transducer.** A machine $U$ *logspace-computes* a function $f$ on bit strings with constant $k$ if, on every input $w$ and with an empty catalytic tape, $U$ halts within $(|w|+2)^k$ steps with output exactly $f(w)$, and its work head stays on the first $k\,\ell(|w|)$ cells of the work tape.
--
--   **Uniform depth.** A language $A$ has *uniform depth* $d$, for a function $d$ on natural numbers, if there are a logspace transducer and a map $w\mapsto I_w$ to circuit-evaluation instances such that for every input $w$:
--
--   1. the transducer outputs the encoding of $I_w$;
--   2. $I_w$ is valid, that is, its output gate exists and every gate has depth at most the depth bound of $I_w$;
--   3. the depth bound of $I_w$ is at most $d(|w|)$;
--   4. the value of $I_w$ is true exactly when $w\in A$.
--
--   A language decided by a logspace-uniform family of fan-in-2 circuits of depth at most $d(n)$ has this property: on input $w$ print the depth bound, the circuit for length $|w|$, the input $w$ and the output gate.
--
--   **Formalization Note** The conversion from a textbook uniform family to this format is not formalized. The instance may depend on all of $w$ and not only on its length, so the property says that $A$ reduces in logspace to the evaluation of explicit circuits of depth at most $d(|w|)$. It is meant as a hypothesis for upper bounds and is not a definition of a circuit class; with $d=0$ it holds for every language in logspace. With an empty catalytic tape the machine model is an ordinary deterministic transducer: read-only input, one binary work tape, write-only output.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 2, Theorem 2 ("For explicit (or logspace-uniform) polynomial-size, fan-in-2 Boolean circuits") and the paragraph "Minor edge cases and variants" ("The same bounds hold for logspace-uniform families of polynomial-size circuits, provided gate descriptions are logspace-accessible in polynomial time and a depth bound D is supplied")

import Mathlib
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates

namespace CatalyticNC2

open CatalyticMatching.General

/-- `U` is a logspace, polynomial-time transducer for the function `f`: on every
input `w`, started with an empty catalytic tape, `U` halts within `(|w| + 2) ^ k`
steps with output exactly `f w`, and its work head stays on the first
`k * logBudget |w|` cells of the work tape, where
`logBudget n = ⌊log₂ (n + 2)⌋ + 1`. -/
def LogspaceComputes (U : Machine) (k : ℕ) (f : List Bool → List Bool) : Prop :=
  ∀ w : List Bool, Evaluates U w [] (f w) (k * logBudget w.length) ((w.length + 2) ^ k)

/-- The language `A` logspace-reduces to the evaluation of explicit fan-in-2 circuits
of depth at most `dep n` on inputs of length `n`: some logspace, polynomial-time
transducer maps every input `w` to the encoding of a valid circuit-evaluation instance
whose depth bound is at most `dep |w|` and whose value is `true` exactly when `w` is
in `A`. Every language decided by a logspace-uniform family of fan-in-2 circuits of
depth at most `dep n` has this property (print the circuit for length `|w|`, then `w`);
that conversion is not formalized here. The instance may depend on all of `w`, so this
is a hypothesis for upper bounds and not a definition of a circuit class. -/
def UniformDepth (A : List Bool → Prop) (dep : ℕ → ℕ) : Prop :=
  ∃ (U : Machine) (k : ℕ) (inst : List Bool → Instance),
    LogspaceComputes U k (fun w => (inst w).encode) ∧
    ∀ w : List Bool, (inst w).Valid ∧ (inst w).depthBound ≤ dep w.length ∧
      ((inst w).value = true ↔ A w)

end CatalyticNC2


