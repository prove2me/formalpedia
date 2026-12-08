-- Prove2me | Definitions.hex_15.hex_a0.Def_TCS500_Check_6685
-- name    : TCS500_Check_6685
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:28.484406+00:00
-- url     : https://prove2.me/theorems/15a0e8d8-b312-51f3-9701-3945af4b9e0b
-- title:
--   TCS-6685 · Busy Beaver $\mathrm{BB}(6)$
-- statement:
--   Determine the exact six-state binary Busy Beaver runtime $\mathrm{BB}(6)=S(6)$ by giving a concrete machine $M_*\in\mathcal M_6$ and proving
--
--   $$
--   M_*\text{ halts on the blank tape},\qquad
--   \forall M\in\mathcal M_6:\ M\text{ halts on the blank tape}\ \Longrightarrow\ T(M)\le T(M_*).
--   $$
--
--   Here $\mathcal M_6$ is the finite class of deterministic six-nonhalting-state, two-symbol Turing machines defined below, and $T(M)$ is the number of transitions through the first entry into the separate halting state. The complete transition table of $M_*$, together with proofs of its halting and universal maximality, specifies the answer exactly as $S(6)=T(M_*)$.
--
--   ### Definitions and conventions
--
--   Machine. Fix the nonhalting states $Q=\{A,B,C,D,E,F\}$, one additional halting state $Z\notin Q$, and the tape alphabet $\{0,1\}$. A machine is a total transition function
--
--   $$
--   \delta:Q\times\{0,1\}\longrightarrow\{0,1\}\times\{-1,+1\}\times(Q\cup\{Z\}).
--   $$
--
--   Thus its description has exactly twelve entries. The three outputs specify the symbol to write, a move of exactly one cell left or right, and the next state, respectively. There are no stationary moves, extra tapes or transitions out of $Z$. Unreachable states and entries are allowed. Different tables need not have different behavior; no symmetry reduction is imposed on the quantified class $\mathcal M_6$.
--
--   Execution. The tape is indexed by all integers. A configuration consists of a state $q$, a head position $h\in\mathbb Z$, and a tape function $\tau:\mathbb Z\to\{0,1\}$. At time zero, $q=A$, $h=0$, and $\tau(i)=0$ for every integer $i$. If $q\ne Z$ and $\delta(q,\tau(h))=(b,d,q')$, one transition replaces $\tau(h)$ by $b$, leaves every other tape cell unchanged, replaces the head position by $h+d$, and enters $q'$. Execution stops immediately on entering $Z$; that final write-and-move transition is included in the count. Each transition costs one step, irrespective of head position or time elapsed. There is no external input, randomness or resource limit.
--
--   Halting time and maximum. A machine halts if its unique execution first enters $Z$ at some positive integer time. Only for such a machine, $T(M)$ denotes this least time. Let $\mathcal H_6\subseteq\mathcal M_6$ be the halting machines. Define
--
--   $$
--   S(6)=\max\{T(M):M\in\mathcal H_6\}.
--   $$
--
--   There are $28^{12}$ tables in $\mathcal M_6$, since each entry has $2\cdot2\cdot7$ choices. The halting subset is nonempty, since a table can send $(A,0)$ directly to $Z$. Hence the maximum exists as a finite positive integer. No value of $T$ on a nonhalting machine is used in the statement or the submitted certificate.
--
--   Answer representation. The runtime of a specified, proved-halting table defines an exact integer through a terminating step-counting computation, even when actually evaluating it is infeasible. The accepted answer need not separately evaluate that computation. In this card, $\mathrm{BB}$ always means the runtime maximum $S$, not the distinct extremal function $\Sigma$ that maximizes the number of ones on the final tape.
--
--   Notation in the context. For positive integer $k$, $2\uparrow\uparrow k$ is a tower of $k$ twos, equivalently $2\uparrow\uparrow1=2$ and $2\uparrow\uparrow(k+1)=2^{(2\uparrow\uparrow k)}$. Three arrows mean iteration of this tower operation: $2\uparrow\uparrow\uparrow1=2$ and $2\uparrow\uparrow\uparrow(k+1)=2\uparrow\uparrow(2\uparrow\uparrow\uparrow k)$.
--
--   Shared definitions for this card include [Uniform computation and bit cost](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model).
--
--   ### Answer criterion
--
--   Supply the complete twelve-entry transition table of a particular $M_*\in\mathcal M_6$, with complete mathematically correct proofs checked in Lean that it halts from the stated blank initial configuration and that every halting $M\in\mathcal M_6$ has $T(M)\le T(M_*)$. These two proofs must establish the exact equality $\mathrm{BB}(6)=T(M_*)$. This is the exact witness criterion, superseding the default numerical tolerance for this card only.
--
--   The witness runtime is an accepted exact finite description of the integer. A simple closed form, decimal expansion, separately evaluated integer literal or full execution trace is not required. A candidate machine without both proofs, an estimated runtime, a one-sided bound, a list of undecided machines or a restatement of the defining maximum is insufficient. Any reduction to representative transition tables must itself be justified as covering the full stated class. A result for a different alphabet, state count, tape convention or final-tape score does not settle this target.
--
--   ### Using the answer checker
--
--   Supply the twelve concrete transitions of the proposed machine in state and symbol order. The Lean argument is `candidate : Atlas500.B.BBWitness`. Import `Definitions.Def_TCS500_Check_6685` and use `TCS500_Check_6685 candidate` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6685, Busy Beaver $\mathrm{BB}(6)$. https://vaclavrozhon.github.io/atlas/index.html#TCS-6685
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Computability.lean
--   Reference: Determination of the fifth Busy Beaver value Version 2, 23 March 2026; first submitted 15 September 2025; also listed in the STOC 2026 proceedings. Full text inspected: §1.1 Theorem 1.1 and Table 1, §1.2 Conjecture 1.1, §2 machine/halting conventions, §6, and Appendix B on the six-state champion and the scope of its formal verification. https://arxiv.org/abs/2509.12337v2

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

def TCS500_Check_6685 (candidate : Atlas500.B.BBWitness) : Prop :=
  Atlas500.B.tcs6685 candidate


