-- Prove2me | Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
-- name    : CatalyticNC2_Evaluates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T06:41:10.845582+00:00
-- url     : https://prove2.me/theorems/95d581a2-a805-545b-8d3b-ddec6d7595d7
-- title:
--   Catalytic evaluation with explicit clean-space and time bounds
-- statement:
--   This file states what it means for a catalytic Turing machine to produce an output within given clean-space and time bounds.
--
--   The machine $M$ is a deterministic machine of the platform's catalytic model: a read-only input tape holding $x$, a binary work tape that is blank at the start, a catalytic tape holding an arbitrary bit string $\tau$ at the start, and a write-only output tape. For bit strings $x$, $\tau$, $y$ and natural numbers $S$, $T$,
--
--   $$\operatorname{Evaluates}(M,x,\tau,y,S,T)$$
--
--   holds when there is a step count $t\le T$ such that the run of $M$ on $(x,\tau)$ is defined for $t$ steps and
--
--   1. after $t$ steps $M$ is in its halted state;
--   2. the output tape then holds exactly $y$;
--   3. the catalytic tape then holds exactly $\tau$;
--   4. at every step $s\le t$ the work head is on one of the work cells $0,\dots,S-1$.
--
--   Here $S$ is the clean space, $|\tau|$ the catalytic space, and $T$ the running time. The predicate is used by every machine-level statement of this mission.
--
--   **Formalization Note** Only work-tape cells count toward $S$; the positions of the input and catalytic heads are not charged. The catalytic tape may hold anything in between, as long as it equals $\tau$ at the halting step. An illegal move (leaving the catalytic tape, or writing on its endmarker) has no successor, so such a run does not satisfy the predicate.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 1, Section 1 (the catalytic-space model) and Theorem 1 (clean bits $S$, catalytic bits $C$, time $T$, exact restoration)

import Mathlib
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine

namespace CatalyticNC2

open CatalyticMatching.General

/-- Machine `M`, started on input `x` with initial catalytic tape `τ`, halts after
at most `T` steps; at that moment its output tape holds exactly `out` and its
catalytic tape again holds exactly `τ`; and at every step up to halting the work
head is on one of the first `S` cells of the (initially blank) work tape. -/
def Evaluates (M : Machine) (x τ out : List Bool) (S T : ℕ) : Prop :=
  ∃ t ≤ T, ∃ c : Configuration M,
    M.run x τ t = some c ∧ c.state = none ∧ c.catalyst = τ ∧ c.output = out ∧
      M.workBound x τ t S

end CatalyticNC2


