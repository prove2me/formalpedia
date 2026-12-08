-- Prove2me | Definitions.hex_d0.hex_1d.Def_TCS500_Check_5651_GFM
-- name    : TCS500_Check_5651_GFM
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T16:19:34.218478+00:00
-- url     : https://prove2.me/theorems/d01d6b51-4d26-5a47-a0d3-37fe4927c94f
-- title:
--   Complexity of recognizing good-for-MDP Büchi automata (TCS-5651)
-- statement:
--   Determine the exact worst-case complexity of deciding whether an explicitly given nondeterministic Büchi word automaton is good for Markov decision processes (MDPs). Find an independently specified complexity class $\mathcal C$ for which the recognition language
--   $$
--   \mathrm{GFM}_{\mathrm B}=\{\langle\mathcal A\rangle : \mathcal A\text{ is a good-for-MDP Büchi automaton}\}
--   $$
--    is complete under deterministic polynomial-time many-one reductions.
--
--   ### Definitions and conventions
--
--   An automaton has a finite nonempty state set $Q$, a finite nonempty alphabet $\Sigma$, an initial state $q_0$, and a complete transition relation $\Delta\subseteq Q\times\Sigma\times Q$. Completeness means that every state and letter admit a transition; a rejecting sink handles missing transitions. A run on $w=a_0a_1\cdots$ follows transitions $(q_i,a_i,q_{i+1})$ from $q_0$. A Büchi automaton has a marked set $F\subseteq\Delta$ and accepts a run when transitions in $F$ occur infinitely often. Its language $L(\mathcal A)$ contains the words with some accepting run.
--
--   A finite Markov decision process (MDP) over $\Sigma$ has finite state and action sets $S,U$, an initial state $s_0$, a nonempty set $U(s)$ of enabled actions at each state, a label $\ell(s,u)\in\Sigma$, and a distribution $P(s,u,\cdot)$ on $S$ for each enabled pair. Distribution entries are real numbers in $[0,1]$ summing to one. A policy maps the observed finite history of states and actions to a distribution on the enabled actions. It generates a path by choosing $u_i$, emitting $\ell(s_i,u_i)$, and sampling $s_{i+1}$ using $P$; products of these conditional probabilities give the path measure. Define
--   $$
--   V_{\mathrm{sem}}(M,\mathcal A)=\sup_\pi\Pr_M^\pi[\ell(s_0,u_0)\ell(s_1,u_1)\cdots\in L(\mathcal A)].
--   $$
--    In the product with $\mathcal A$, a policy observes the joint state $(s_i,q_i)$, chooses an enabled pair consisting of $u_i$ and a transition $(q_i,\ell(s_i,u_i),q_{i+1})$, then samples $s_{i+1}$ from $P(s_i,u_i,\cdot)$. Thus the automaton choice precedes that next random state and sees no future. Let $V_{\mathrm{syn}}(M,\mathcal A)$ be the supremum, over all such history-dependent randomized product policies, of the probability that the selected automaton run satisfies its Büchi condition. The automaton is good-for-MDP (GFM) if $V_{\mathrm{syn}}(M,\mathcal A)=V_{\mathrm{sem}}(M,\mathcal A)$ for every finite MDP over its alphabet and every initial MDP state. The product policy may depend on the MDP. This is exact equality of probabilities, without approximation or a probability-one promise.
--
--   Only the automaton is input to recognition. States, letters and transitions are explicitly enumerated, including one acceptance mark per transition. The input size $n$ is the total bit length. The numbers of states and letters are unbounded, and malformed descriptions are rejected. Computational bounds use uniform Turing machines and worst-case resource use over inputs of length at most $n$, with exact acceptance and no randomized error. A polynomial-time many-one reduction from a language $X$ to $Y$ is a total deterministic polynomial-time function $f$ with $x\in X\iff f(x)\in Y$. A language is $\mathcal C$-complete if it belongs to $\mathcal C$ and every language in $\mathcal C$ reduces to it in this sense. Use the shared definitions of [P and NP](definitions.html#p-np), [PSPACE](definitions.html#space) and [EXP, also called EXPTIME](definitions.html#exponential-time).
--
--   ### Answer criterion
--
--   Supply an independent machine, resource or logical definition of a complexity class $\mathcal C$. Prove in Lean that $\mathrm{GFM}_{\mathrm B}$ belongs to $\mathcal C$ and that every language in $\mathcal C$ admits a deterministic polynomial-time many-one reduction to $\mathrm{GFM}_{\mathrm B}$. A class specified as the reduction cone of this recognition language would make completeness automatic and fails the independence requirement.
--
--   ### Submitting an answer
--
--   Import `Definitions.Def_TCS500_Check_5651_GFM`, supply an independently specified complexity class, and prove that the resulting proposition holds.
-- source:
--   TCS-5651, Complexity of recognizing good-for-MDP Büchi automata. https://vaclavrozhon.github.io/atlas/#TCS-5651
--   Li, Yong; Paul, Soumyajit; Schewe, Sven; Tang, Qiyi Word Automata with Limited Nondeterminism (Invited Talk) 2026 Published 24 August 2026; §2 automata and MDP conventions, §4 GFG semantics and unrestricted-priority complexity, §5 GFM semantics and Theorem 10, final open questions p. 3:16. https://doi.org/10.4230/LIPIcs.CONCUR.2026.3
--   https://doi.org/10.4230/LIPIcs.CONCUR.2026.3

import Definitions.hex_58.hex_7e.Def_TCS500_A_Concurrency

def TCS500_Check_5651_GFM (answer : AtlasA.Lang → Prop) : Prop := AtlasA.completeFor answer AtlasA.buchiRecognition


