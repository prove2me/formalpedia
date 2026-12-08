-- Prove2me | Definitions.hex_8d.hex_d5.Def_QBehNSA_NPA
-- name    : QBehNSA_NPA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:54.45509+00:00
-- url     : https://prove2.me/theorems/8dd5774e-2558-5b7f-8826-3ff759a6e374
-- title:
--   The NPA level $\mathcal Q_\ell$ of the four-input binary scenario
-- statement:
--   Letters $a_1,\dots,a_4$ (Alice's outcome-1 projectors) and $b_1,\dots,b_4$ (Bob's). A word of length $\le\ell$ is a finite sequence of letters, the empty word included; $u^\dagger$ is the reversed word. Two words are identified when they agree modulo $a_i^2=a_i$, $b_j^2=b_j$, $a_ib_j=b_ja_i$; the normal form of a word is its $a$-subword and its $b$-subword with adjacent repeated letters collapsed.
--
--   $p\in\mathcal Q_\ell$ iff there is a complex Hermitian positive semidefinite matrix $\Gamma$ indexed by the words of length $\le\ell$ such that $\Gamma_{u,v}=\Gamma_{u',v'}$ whenever $u^\dagger v$ and $u'^\dagger v'$ have the same normal form, $\Gamma_{\emptyset,\emptyset}=1$, and
--
--   $$
--   p(1,1\mid i,j)=\Gamma_{a_i,b_j},\quad p(1,0\mid i,j)=\Gamma_{\emptyset,a_i}-\Gamma_{a_i,b_j},\quad p(0,1\mid i,j)=\Gamma_{\emptyset,b_j}-\Gamma_{a_i,b_j},\quad p(0,0\mid i,j)=1-\Gamma_{\emptyset,a_i}-\Gamma_{\emptyset,b_j}+\Gamma_{a_i,b_j}.
--   $$
--
--   This is the standard level-$\ell$ set of the Navascués–Pironio–Acín hierarchy (Ref. [5] of the paper) for this scenario.
--
--   **Formalization Note** The paper does not restate $\mathcal Q_\ell$; this is the standard integer-level hierarchy with the outcome-1 projectors as letters. The entries are written as $\Gamma_{u,v}=y(\text{normal form of }u^\dagger v)$ for a function $y$; for $\ell\ge1$ the four constraints use the rows $\emptyset,a_i,b_j$ of $\Gamma$, so this is the moment-matrix definition.
-- source:
--   Gao, Ji, Liu, Quantum Behaviors Are Not Semialgebraic, arXiv:2609.18865v1, Sec. S7, p. 11; Eq. (17), p. 4; Ref. [5]

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models

open scoped ComplexOrder

namespace QBehNSA

/-!
# The level-`ℓ` NPA set `Q_ℓ` of the four-input binary scenario

Gao, Ji, Liu, *Quantum Behaviors Are Not Semialgebraic*, arXiv:2609.18865v1, Sec. S7, p. 11 and
p. 4, which use "the standard complete NPA hierarchy [5]" (Navascués–Pironio–Acín, New J. Phys.
10, 073013 (2008)) without restating it. This is the standard integer-level hierarchy for this
scenario with the outcome-1 projectors as letters.

* Letters: `a_i = Sum.inl i` (Alice's projector `A_i`) and `b_j = Sum.inr j` (Bob's `B_j`),
  `i, j ∈ Fin 4`; outcome-0 operators are `I − A_i`, `I − B_j`.
* `NPAWord ℓ`: words of length `≤ ℓ` in the eight letters (the empty word included), as
  `Σ k ≤ ℓ, (Fin k → Letter)`.
* `normalForm w`: the normal form of a word modulo `a_i² = a_i`, `b_j² = b_j`,
  `a_i b_j = b_j a_i`: since the `a`'s commute with the `b`'s, a word equals its `a`-subword
  times its `b`-subword, and each subword is reduced by collapsing adjacent repeated letters
  (`x x → x`); this rewriting is confluent, so the pair of reduced subwords is a normal form.
* `NPALevel ℓ = Q_ℓ`: the behaviors `p` for which some complex Hermitian positive semidefinite
  moment matrix `Γ` indexed by `NPAWord ℓ` has `Γ_{u,v} = y(normalForm(u† v))` (`u†` is the
  reversed word) for some `y`, i.e. `Γ_{u,v} = Γ_{u',v'}` whenever `u†v` and `u'†v'` have the same
  normal form; `Γ_{∅,∅} = 1`; and
  `p(1,1|i,j) = Γ_{a_i,b_j}`, `p(1,0|i,j) = Γ_{∅,a_i} − Γ_{a_i,b_j}`,
  `p(0,1|i,j) = Γ_{∅,b_j} − Γ_{a_i,b_j}`, `p(0,0|i,j) = 1 − Γ_{∅,a_i} − Γ_{∅,b_j} + Γ_{a_i,b_j}`.
  The entries are written through `y` at the normal forms `([i],[j])`, `([i],[])`, `([],[j])`,
  `([],[])`, which are the normal forms of `a_i†b_j`, `∅†a_i`, `∅†b_j`, `∅†∅`; for `ℓ ≥ 1`
  these words are rows/columns of `Γ`, so this is the moment-matrix definition verbatim.
-/

/-- The eight NPA letters: `Sum.inl i` is Alice's outcome-1 projector `A_i`, `Sum.inr j` is
Bob's `B_j`. -/
abbrev Letter : Type := Fin 4 ⊕ Fin 4

/-- Words of length at most `ℓ` in the eight letters (the empty word included). -/
abbrev NPAWord (ℓ : ℕ) : Type := Σ k : Fin (ℓ + 1), (Fin k → Letter)

/-- The list of letters of a word. -/
def NPAWord.toList {ℓ : ℕ} (w : NPAWord ℓ) : List Letter := List.ofFn w.2

/-- Normal form of a word modulo `a_i² = a_i`, `b_j² = b_j`, `a_i b_j = b_j a_i`: the reduced
`a`-subword and the reduced `b`-subword (adjacent repeated letters collapsed). -/
def normalForm (l : List Letter) : List (Fin 4) × List (Fin 4) :=
  ((l.filterMap Sum.getLeft?).destutter (· ≠ ·), (l.filterMap Sum.getRight?).destutter (· ≠ ·))

/-- **The NPA level `Q_ℓ`** of the four-input binary scenario (arXiv:2609.18865v1, Sec. S7,
p. 11; Eq. (17), p. 4; Ref. [5]): there is a positive semidefinite moment matrix `Γ` on words of
length `≤ ℓ` whose entries depend only on the normal form of `u† v`, with `Γ_{∅,∅} = 1`, that
reproduces `p` through `p(1,1|i,j) = Γ_{a_i,b_j}` and the complements. -/
def NPALevel (ℓ : ℕ) : Set (Behavior (Fin 4) (Fin 4) 2 2) :=
  {p | ∃ (Γ : Matrix (NPAWord ℓ) (NPAWord ℓ) ℂ) (y : List (Fin 4) × List (Fin 4) → ℂ),
      Γ.PosSemidef ∧ (∀ u v, Γ u v = y (normalForm (u.toList.reverse ++ v.toList))) ∧
      y ([], []) = 1 ∧
      ∀ i j, (p (1, 1, i, j) : ℂ) = y ([i], [j]) ∧
        (p (1, 0, i, j) : ℂ) = y ([i], []) - y ([i], [j]) ∧
        (p (0, 1, i, j) : ℂ) = y ([], [j]) - y ([i], [j]) ∧
        (p (0, 0, i, j) : ℂ) = 1 - y ([i], []) - y ([], [j]) + y ([i], [j])}

end QBehNSA


