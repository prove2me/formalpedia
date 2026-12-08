-- Prove2me | Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA
-- name    : AHU_Automata_NDFA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:52:33.912203+00:00
-- url     : https://prove2.me/theorems/15f71e7d-a0d6-5ae0-9a05-c6d34d82920f
-- title:
--   Nondeterministic finite automata with ε-moves, their moves and languages, and DFAs
-- statement:
--   A **nondeterministic finite automaton** (NDFA) $M=(S,I,\delta,s_0,F)$ has a finite set $S$ of states, an alphabet $I$, a state transition function $\delta: S\times(I\cup\{\epsilon\})\to\mathcal P(S)$, an initial state $s_0\in S$ and final states $F\subseteq S$. An instantaneous description (ID) is a pair $(s,w)$, $s\in S$, $w\in I^*$. If $\delta(s,a)$ contains $s'$ then $(s,aw)\vdash(s',w)$ for every $w\in I^*$, where $a$ is $\epsilon$ or a symbol of $I$; $\vdash^*$ is the reflexive and transitive closure of $\vdash$. $M$ accepts $w$ if $(s_0,w)\vdash^*(s,\epsilon)$ for some $s\in F$, and $L(M)$ is the set of accepted strings.
--
--   A **deterministic finite automaton** (DFA) is an NDFA with $\delta(s,\epsilon)=\emptyset$ for all $s\in S$ and $\|\delta(s,a)\|\le1$ for all $s\in S$, $a\in I$.
--
--   **Formalization Note** $I\cup\{\epsilon\}$ is `Option I` (`none` is $\epsilon$). The state set is a type `S`; the theorems require `[Fintype S]`. Cardinalities of transition sets are `Set.encard` (an infinite set would have `encard = ⊤`, never `0`). The book's DFA allows missing moves ($\|\delta(s,a)\|\le 1$), and so does `IsDFA`.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §9.1, pp. 319–320 (NDFA) and p. 324 (DFA)

import Mathlib

/-!
Nondeterministic and deterministic finite automata — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §9.1, pp. 319–320 (NDFA, instantaneous descriptions,
moves, acceptance) and p. 324 (DFA).

An NDFA `M = (S, I, δ, s₀, F)` has a finite set of states `S` (the theorems put `[Fintype S]` on
the state type), an alphabet `I`, a transition function `δ : S × (I ∪ {ε}) → 𝒫(S)` (here
`I ∪ {ε}` is `Option I`, with `none` playing `ε`), an initial state `s₀` and final states `F ⊆ S`.
-/

namespace AHU.Automata

/-- A nondeterministic finite automaton `M = (S, I, δ, s₀, F)` (p. 319).  `δ s none` is `δ(s, ε)`
and `δ s (some a)` is `δ(s, a)` for `a ∈ I`. -/
structure NDFA (I : Type) (S : Type) where
  /-- the state transition function `δ : S × (I ∪ {ε}) → 𝒫(S)` -/
  δ : S → Option I → Set S
  /-- the initial state `s₀` -/
  s₀ : S
  /-- the set `F ⊆ S` of final (accepting) states -/
  F : Set S

namespace NDFA

variable {I S : Type} (M : NDFA I S)

/-- One move `⊢` between instantaneous descriptions `(s, w)` (p. 320): if `δ(s, a)` contains `s'`
then `(s, aw) ⊢ (s', w)` for every `w ∈ I*`, where `a` is either `ε` (the input is not consumed)
or a symbol of `I` (which must be the next input symbol and is consumed). -/
def Move : S × List I → S × List I → Prop
  | (s, w), (s', w') =>
      (s' ∈ M.δ s none ∧ w' = w) ∨ ∃ a : I, s' ∈ M.δ s (some a) ∧ w = a :: w'

/-- `⊢*`: the reflexive and transitive closure of `⊢` (p. 320). -/
def Reaches : S × List I → S × List I → Prop :=
  Relation.ReflTransGen M.Move

/-- The language `L(M)` accepted by `M` (p. 320): the strings `w` with `(s₀, w) ⊢* (s, ε)` for
some `s ∈ F`. -/
def language : Language I :=
  {w | ∃ s ∈ M.F, M.Reaches (M.s₀, w) (s, [])}

/-- `M` is a deterministic finite automaton (p. 324): an NDFA such that `δ(s, ε) = ∅` for all
`s ∈ S` and `‖δ(s, a)‖ ≤ 1` for all `s ∈ S` and `a ∈ I`. -/
def IsDFA : Prop :=
  (∀ s : S, M.δ s none = ∅) ∧ ∀ (s : S) (a : I), (M.δ s (some a)).encard ≤ 1

end NDFA

end AHU.Automata


