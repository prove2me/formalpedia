-- Prove2me | Definitions.hex_e3.hex_d0.Def_AHU_Hierarchy_ERegex
-- name    : AHU_Hierarchy_ERegex
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:22:21.246552+00:00
-- url     : https://prove2.me/theorems/e3d0f488-8f98-5001-b4bf-9699e937e443
-- title:
--   Extended and semiextended regular expressions; CYCLE and yardsticks (§11.3)
-- statement:
--   An **extended regular expression** over an alphabet $\Sigma$: $\epsilon$, $\emptyset$ and $a$ ($a\in\Sigma$) denote $\{\epsilon\}$, the empty set and $\{a\}$; if $R_1,R_2$ denote $L_1,L_2$ then $(R_1+R_2)$, $(R_1\cdot R_2)$, $(R_1^*)$, $(R_1\cap R_2)$ and $(\neg R_1)$ denote $L_1\cup L_2$, $L_1L_2$, $L_1^*$, $L_1\cap L_2$ and $\Sigma^*-L_1$ (p. 410). An extended regular expression without complementation signs is **semiextended**. For a string $x$, $\mathrm{CYCLE}(x)=\{zy\mid x=yz\}$; for a marker symbol $\#$ not occurring in $x$, $\mathrm{CYCLE}(x\#)$ is a **yardstick** of length $|x\#|$ (p. 411).
--
--   **Formalization Note** The length $|R|$ of an expression is measured as `size`, the number of occurrences of symbols, $\epsilon$, $\emptyset$ and operators; the written length of $R$ is within constant factors of it, and every statement of §11.3–11.4 bounds lengths only up to constant factors. `denote Sig R` takes complements with respect to `Sig`$^*$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 11.3, pp. 410–411

import Mathlib

/-!
Extended and semiextended regular expressions, and yardsticks — Aho, Hopcroft & Ullman,
*The Design and Analysis of Computer Algorithms* (1974), §11.3, pp. 410–411.

Definition (p. 410).  An extended regular expression over an alphabet `Σ`:
1. `ε`, `∅` and `a` (`a ∈ Σ`) denote `{ε}`, the empty set and `{a}`;
2. if `R₁`, `R₂` denote `L₁`, `L₂`, then `(R₁ + R₂)`, `(R₁ · R₂)`, `(R₁*)`, `(R₁ ∩ R₂)` and `(¬R₁)`
   denote `L₁ ∪ L₂`, `L₁L₂`, `L₁*`, `L₁ ∩ L₂` and `Σ* − L₁`.
An extended regular expression without complementation signs is *semiextended*.

Yardsticks (p. 411).  `CYCLE(x) = {zy | x = yz}`; for `#` a marker symbol not occurring in `x`,
`CYCLE(x#)` is a *yardstick* of length `|x#|`.

The length `|R|` of an expression is measured here as the number of symbol and operator
occurrences (`ERegex.size`); the written length of `R` (with the parentheses it needs) lies between
a constant multiple of `size R` and `size R` divided by a constant, which is all the statements of
§11.3–11.4 depend on (they bound lengths up to constant factors).
-/

namespace AHU.Hierarchy

/-- Extended regular expressions over symbols of type `α` (p. 410). -/
inductive ERegex (α : Type) where
  /-- `∅` -/
  | zero : ERegex α
  /-- `ε` -/
  | epsilon : ERegex α
  /-- a symbol `a` -/
  | char : α → ERegex α
  /-- `(R₁ + R₂)` -/
  | plus : ERegex α → ERegex α → ERegex α
  /-- `(R₁ · R₂)` -/
  | comp : ERegex α → ERegex α → ERegex α
  /-- `(R₁*)` -/
  | star : ERegex α → ERegex α
  /-- `(R₁ ∩ R₂)` -/
  | inter : ERegex α → ERegex α → ERegex α
  /-- `(¬R₁)` -/
  | compl : ERegex α → ERegex α

namespace ERegex

variable {α : Type}

/-- Concatenation of two sets of strings, `L₁L₂ = {uv | u ∈ L₁, v ∈ L₂}`. -/
def concatSet (A B : Set (List α)) : Set (List α) :=
  {w | ∃ u ∈ A, ∃ v ∈ B, w = u ++ v}

/-- Kleene closure, `L* = {u₁u₂⋯u_m | m ≥ 0, uᵢ ∈ L}`. -/
def starSet (A : Set (List α)) : Set (List α) :=
  {w | ∃ L : List (List α), (∀ u ∈ L, u ∈ A) ∧ w = L.flatten}

/-- The set denoted by `R` when the alphabet is `Σ = Sig` (p. 410); complementation is with respect to
`Σ*`. -/
def denote (Sig : Set α) : ERegex α → Set (List α)
  | zero => ∅
  | epsilon => {[]}
  | char a => {[a]}
  | plus R S => denote Sig R ∪ denote Sig S
  | comp R S => concatSet (denote Sig R) (denote Sig S)
  | star R => starSet (denote Sig R)
  | inter R S => denote Sig R ∩ denote Sig S
  | compl R => {w | (∀ a ∈ w, a ∈ Sig) ∧ w ∉ denote Sig R}

/-- `R` is semiextended: it has no complementation sign (p. 410). -/
def IsSemiextended : ERegex α → Prop
  | zero => True
  | epsilon => True
  | char _ => True
  | plus R S => R.IsSemiextended ∧ S.IsSemiextended
  | comp R S => R.IsSemiextended ∧ S.IsSemiextended
  | star R => R.IsSemiextended
  | inter R S => R.IsSemiextended ∧ S.IsSemiextended
  | compl _ => False

/-- The length `|R|`: the number of occurrences of symbols, `ε`, `∅` and operators in `R`. -/
def size : ERegex α → ℕ
  | zero => 1
  | epsilon => 1
  | char _ => 1
  | plus R S => R.size + S.size + 1
  | comp R S => R.size + S.size + 1
  | star R => R.size + 1
  | inter R S => R.size + S.size + 1
  | compl R => R.size + 1

end ERegex

/-- `CYCLE(x) = {zy | x = yz}`, the cyclic permutations of `x` (p. 411). -/
def CYCLE {α : Type} (x : List α) : Set (List α) :=
  {w | ∃ y z, x = y ++ z ∧ w = z ++ y}

/-- `Y` is a yardstick of length `m` (p. 411): `Y = CYCLE(x#)` for a string `x` and a marker
symbol `#` not occurring in `x`, with `m = |x#|`. -/
def IsYardstick {α : Type} (Y : Set (List α)) (m : ℕ) : Prop :=
  ∃ (x : List α) (h : α), h ∉ x ∧ Y = CYCLE (x ++ [h]) ∧ m = x.length + 1

end AHU.Hierarchy


