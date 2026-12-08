-- Prove2me | Definitions.hex_e2.hex_6a.Def_TCS500_Check_5651
-- name    : TCS500_Check_5651
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:19.396247+00:00
-- url     : https://prove2.me/theorems/e26af783-66e4-5760-a3ec-fdd442d5d342
-- title:
--   TCS-5651 · Recognizing good-for-games and good-for-MDP automata
-- statement:
--   Determine the exact worst-case computational complexity of each of the following two recognition languages:
--
--   $$
--   \mathrm{GFG}_{\mathrm{par}}=\{\langle\mathcal A\rangle:\mathcal A\text{ is a good-for-games parity automaton}\},\qquad \mathrm{GFM}_{\mathrm B}=\{\langle\mathcal A\rangle:\mathcal A\text{ is a good-for-MDP Büchi automaton}\}.
--   $$
--
--    The input is an explicit finite nondeterministic automaton, and the number of parity priorities is unbounded and part of the first input. The requested classification is for each language separately, with matching complexity-class upper and hardness bounds under deterministic polynomial-time many-one reductions. The source's two recognition tasks are retained; no particular class membership conjecture is substituted for either classification.
--
--   ### Definitions and conventions
--
--   An automaton has a finite nonempty state set $Q$, a finite nonempty alphabet $\Sigma$, an initial state $q_0$, and a complete transition relation $\Delta\subseteq Q\times\Sigma\times Q$. Completeness means that every state and letter admit a transition; a rejecting sink handles missing transitions. A run on $w=a_0a_1\cdots$ follows transitions $(q_i,a_i,q_{i+1})$ from $q_0$. A parity automaton has a map $p:\Delta\to\mathbb N$ and accepts a run when the largest priority appearing infinitely often is even. A Büchi automaton has a marked set $F\subseteq\Delta$ and accepts a run when transitions in $F$ occur infinitely often. Its language $L(\mathcal A)$ contains the words with some accepting run. A good-for-games (GFG) automaton admits a single deterministic rule that selects each next transition using only the finite input prefix read so far, so that its induced run accepts every $w\in L(\mathcal A)$. The rule may remember the entire past; it cannot inspect future letters. One rule must work on all words.
--
--   A finite Markov decision process (MDP) over $\Sigma$ has finite state and action sets $S,U$, an initial state $s_0$, a nonempty set $U(s)$ of enabled actions at each state, a label $\ell(s,u)\in\Sigma$, and a distribution $P(s,u,\cdot)$ on $S$ for each enabled pair. Distribution entries are real numbers in $[0,1]$ summing to one. A policy maps the observed finite history of states and actions to a distribution on the enabled actions. It generates a path by choosing $u_i$, emitting $\ell(s_i,u_i)$, and sampling $s_{i+1}$ using $P$; products of these conditional probabilities give the path measure. Define
--
--   $$
--   V_{\mathrm{sem}}(M,\mathcal A)=\sup_\pi\Pr_M^\pi[\ell(s_0,u_0)\ell(s_1,u_1)\cdots\in L(\mathcal A)].
--   $$
--
--    In the product with $\mathcal A$, a policy observes the joint state $(s_i,q_i)$, chooses an enabled pair consisting of $u_i$ and a transition $(q_i,\ell(s_i,u_i),q_{i+1})$, then samples $s_{i+1}$ from $P(s_i,u_i,\cdot)$. Thus the automaton choice precedes that next random state and sees no future. Let $V_{\mathrm{syn}}(M,\mathcal A)$ be the supremum, over all such history-dependent randomized product policies, of the probability that the selected automaton run satisfies its Büchi condition. The automaton is good-for-MDP (GFM) if $V_{\mathrm{syn}}(M,\mathcal A)=V_{\mathrm{sem}}(M,\mathcal A)$ for every finite MDP over its alphabet and every initial MDP state. The product policy may depend on the MDP. This is exact equality of probabilities, without approximation or a probability-one promise.
--
--   Only the automaton is input to recognition; MDPs, policies and GFG rules are quantified objects. States, letters and transitions are explicitly enumerated; indices and priorities use binary integers with delimiters. Input size $n$ is the total bit length, and invalid descriptions are rejected. The alphabet size, graph size and number of priorities are not fixed parameters. Computational bounds use uniform Turing machines and worst-case resource use over inputs of length at most $n$, with exact acceptance and no randomized error. A polynomial-time many-one reduction from a language $X$ to $Y$ is a total deterministic polynomial-time function $f$ with $x\in X\iff f(x)\in Y$. A language is $\mathcal C$-complete if it belongs to $\mathcal C$ and every language in $\mathcal C$ reduces to it in this sense. Use the shared definitions of [P and NP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np), [PSPACE](https://vaclavrozhon.github.io/atlas/definitions.html#space) and [EXP, also called EXPTIME](https://vaclavrozhon.github.io/atlas/definitions.html#exponential-time).
--
--   Shared definitions for this card include [Input encodings and size parameters](https://vaclavrozhon.github.io/atlas/definitions.html#encoding), [Uniform computation and bit cost](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model), [Languages, P, NP and coNP](https://vaclavrozhon.github.io/atlas/definitions.html#p-np), [Decision and search reductions](https://vaclavrozhon.github.io/atlas/definitions.html#reductions), [L, NL and PSPACE](https://vaclavrozhon.github.io/atlas/definitions.html#space), [EXP, NEXP and their complements](https://vaclavrozhon.github.io/atlas/definitions.html#exponential-time), [Graphs and structural size](https://vaclavrozhon.github.io/atlas/definitions.html#graphs), [Finite words and finite automata](https://vaclavrozhon.github.io/atlas/definitions.html#automata).
--
--   ### Answer criterion
--
--   Give Lean-checked matching complexity classifications for both recognition languages with the specified explicit input encoding and reduction convention. For each claimed complete class $\mathcal C$, prove the resource upper bound and $\mathcal C$-hardness. Any other class used in the answer must have an independent machine/resource or logical definition, not a definition that merely renames this recognition problem or the collection of problems reducible to it. The precision requested is complexity-class completeness under polynomial-time many-one reductions, not an exact leading constant in running time. An isolated improvement of one bound, an algorithm requiring a fixed priority count, or a result only for one recognition language is partial progress. Numerical approximation of the MDP values is not the acceptance criterion.
--
--   Submit the two class definitions, in parity then Büchi order, with their independent machine, resource or logical characterizations before supplying the completeness proofs. The proofs must apply to these submitted classes.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean arguments are `parityClass : AtlasA.Lang → Prop`, `büchiClass : AtlasA.Lang → Prop`. Import `Definitions.Def_TCS500_Check_5651` and use `TCS500_Check_5651 parityClass büchiClass` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-5651, Recognizing good-for-games and good-for-MDP automata. https://vaclavrozhon.github.io/atlas/index.html#TCS-5651
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/ProbAutomata.lean
--   Reference: Word Automata with Limited Nondeterminism (Invited Talk) Published 24 August 2026; §2 automata and MDP conventions, §4 GFG semantics and unrestricted-priority complexity, §5 GFM semantics and Theorem 10, final open questions p. 3:16. https://doi.org/10.4230/LIPIcs.CONCUR.2026.3

import Definitions.hex_58.hex_7e.Def_TCS500_A_Concurrency

def TCS500_Check_5651 (parityClass : AtlasA.Lang → Prop) (büchiClass : AtlasA.Lang → Prop) : Prop :=
  AtlasA.TCS5651 parityClass büchiClass


