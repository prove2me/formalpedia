-- Prove2me | Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
-- name    : QuantumUC_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:00.041882+00:00
-- url     : https://prove2.me/theorems/8fffd6de-3f40-5406-98e7-95c1bf425ca2
-- title:
--   Preliminaries: negligible and overwhelming functions, keywords, message encoding, (classical) superoperators, $E_{\mathrm{class}}$
-- statement:
--   Bitstrings $\{0,1\}^*$ are lists of booleans, $\varepsilon$ the empty list.
--
--   * A nonnegative $\mu:\mathbb N\to\mathbb R$ is **negligible** if for every $c>0$ and all sufficiently large $k$, $\mu(k)<k^{-c}$; a nonnegative $f$ is **overwhelming** if $f\ge1-\mu$ for a negligible $\mu$ (p. 9).
--   * **Keywords** (p. 9: fixed but arbitrary, distinct non-empty words): the $n$-th keyword is $1^{n+1}$; `environment`, `adversary`, `commit`, `open`, `committed` are keywords $0,\dots,4$.
--   * A tuple of bitstrings is encoded injectively by doubling every bit and ending every component with $01$ (`tup`); the classical part $(id_{sender},id_{rcpt},m)$ of a message (p. 11) is `msg` and is parsed by `parseMsg` ("could not be parsed" = no parse).
--   * An operator on $\mathbb C^N$ ($N$ countable, e.g. $\{0,1\}^*$; p. 10) is its coefficient array in the computational basis. A **superoperator** is a completely positive trace-preserving map, here the published `IsTraceClassChannel`. The **classical superoperator** of a randomized function $F:N_1\to N_2$ is $E(\rho)=\sum_{x,y}\Pr[F(x)=y]\langle x|\rho|x\rangle|y\rangle\langle y|$; $E$ is classical iff it equals such a map on density operators; $E_{\mathrm{class}}(\rho)=\sum_x\langle x|\rho|x\rangle|x\rangle\langle x|$ (p. 10).
--   * The local registers of a machine are $H_{state}\otimes H_{class}\otimes H_{quant}$, each $\mathbb C^{\{0,1\}^*}$ (p. 11). `classRewrite g` measures $H_{class}$ (outcome $x$) and initializes it with $g(x)$, leaving $H_{state}$ and $H_{quant}$ untouched; `keepClass S` keeps the block of outcomes in $S$; `conjBy U` is $\rho\mapsto U\rho U^\dagger$.
--
--   **Formalization Note** The keyword choice and the tuple code are one fixed choice; every statement of the paper is invariant under renaming keywords and under a change of injective encoding.
-- source:
--   arXiv:0910.2912v1, Section 1.7, pp. 9-10; Section 2, p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33

set_option autoImplicit false

noncomputable section
open Classical

/-!
# Preliminaries (Section 1.7): negligible functions, keywords, message encoding, superoperators

Unruh, *Universally Composable Quantum Multi-Party Computation*, arXiv:0910.2912v1, Section 1.7
(pp. 9-11).

* Bitstrings `{0,1}*` are `Str := List Bool`; `ε` is `[]`.
* `Negligible`, `Overwhelming` (p. 9), with the paper's strict inequality `μ(k) < k^{-c}`.
* Keywords (p. 9, "fixed but arbitrary, distinct non-empty words"): `kw n = 1^{n+1}`, one fixed
  choice of pairwise distinct non-empty words. Every statement of the paper is invariant under a
  renaming of the keywords, so a fixed choice loses nothing.
* `tup` is a fixed injective (prefix-free) encoding of finite tuples of bitstrings into one bitstring
  (each bit doubled, each component terminated by `01`); `msg a b m` encodes the classical message
  `(id_sender, id_rcpt, m)` (p. 11) and `parseMsg` parses it ("could not be parsed" = `none`).
* Hilbert spaces `ℂ^N` (p. 10) are represented by their computational bases: an operator on
  `ℂ^N` is its coefficient array `Matrix N N ℂ` (no finite-dimensional cutoff, `N` may be
  `{0,1}*`). A superoperator (completely positive trace-preserving map, p. 10) is the published
  `IsTraceClassChannel` (linear on trace class, every finite ampliation maps density operators to
  density operators). Density operators are the published `IsDensity` (positive, trace class,
  trace one).
* Classical superoperators and `E_class` (p. 10), and the measure-and-rewrite operation on the
  classical message register used by corruption parties, dummy parties and the dummy adversary.
-/

namespace QuantumUC

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel IsDensity)

/-- Bitstrings `{0,1}*`; `ε = []`. -/
abbrev Str := List Bool

/-! ### Negligible and overwhelming functions (p. 9) -/

/-- p. 9: "A nonnegative function `μ` is called negligible if for all `c > 0` and all sufficiently
large `k`, `μ(k) < k^{-c}`." -/
def Negligible (μ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ μ k) ∧ ∀ c : ℝ, 0 < c → ∃ k₀ : ℕ, ∀ k ≥ k₀, μ k < (k : ℝ) ^ (-c)

/-- p. 9: "A nonnegative function `f` is called overwhelming if `f ≥ 1 − μ` for some negligible
`μ`." -/
def Overwhelming (f : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ f k) ∧ ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ k, 1 - μ k ≤ f k

/-! ### Keywords (p. 9) -/

/-- The `n`-th keyword `1^{n+1}`: pairwise distinct, non-empty. -/
def kw (n : ℕ) : Str := List.replicate (n + 1) true

/-- The keyword `environment`. -/
def environment : Str := kw 0
/-- The keyword `adversary`. -/
def adversary : Str := kw 1
/-- The keyword `commit` (Definition 7). -/
def kwCommit : Str := kw 2
/-- The keyword `open` (Definition 7). -/
def kwOpen : Str := kw 3
/-- The keyword `committed` (Definition 7). -/
def kwCommitted : Str := kw 4

/-! ### Encoding of tuples and messages -/

/-- One component of a tuple: every bit doubled, terminated by `01`. -/
def encElem (s : Str) : Str := s.flatMap (fun b => [b, b]) ++ [false, true]

/-- Injective, prefix-free encoding of a finite tuple of bitstrings. -/
def tup (l : List Str) : Str := (l.map encElem).flatten

/-- Decoding along an encoding `f`: the (unique, for injective `f`) preimage, if any. -/
def decodeVia {α : Type} (f : α → Str) (s : Str) : Option α :=
  if h : ∃ a, f a = s then some (Classical.choose h) else none

/-- Parse a bitstring as a tuple. -/
def untup (s : Str) : Option (List Str) := decodeVia tup s

/-- The classical part `(id_sender, id_rcpt, m)` of a message (p. 11). -/
def msg (snd rcpt m : Str) : Str := tup [snd, rcpt, m]

/-- Parse the content of `H_class` as `(id_sender, id_rcpt, m)`; `none` = "could not be parsed". -/
def parseMsg (c : Str) : Option (Str × Str × Str) :=
  match untup c with
  | some [a, b, m] => some (a, b, m)
  | _ => none

/-- A natural number as a bitstring (unary, `1^j`). -/
def natStr (j : ℕ) : Str := List.replicate j true

/-- A bit as the one-bit string. -/
def bitStr (b : Bool) : Str := [b]

/-! ### Operators and superoperators on `ℂ^N` (p. 10) -/

/-- An operator on `ℂ^N`, as its coefficient array in the computational basis. -/
abbrev Op (N : Type) := Matrix N N ℂ

/-- A map from operators on `ℂ^N₁` to operators on `ℂ^N₂`. -/
abbrev Superop (N₁ N₂ : Type) := Op N₁ → Op N₂

/-- p. 10: a superoperator is a completely positive trace-preserving map; here the published
`IsTraceClassChannel` (complex-linear on trace class, every finite ampliation maps density
operators to density operators). -/
def IsSuperop {N₁ N₂ : Type} (E : Superop N₁ N₂) : Prop := IsTraceClassChannel E

/-- p. 10: the classical superoperator of the randomized function `F : N₁ → N₂`:
`E(ρ) = Σ_{x,y} Pr[F(x) = y] ⟨x|ρ|x⟩ |y⟩⟨y|`. -/
def classicalSuperop {N₁ N₂ : Type} (F : N₁ → PMF N₂) : Superop N₁ N₂ :=
  fun ρ y y' => if y = y' then ∑' x : N₁, (((F x) y).toReal : ℂ) * ρ x x else 0

/-- p. 10: `E` is classical iff there is a randomized function `F` with
`E(ρ) = Σ Pr[F(x) = y] ⟨x|ρ|x⟩ |y⟩⟨y|` for all density operators `ρ ∈ P(ℂ^{N₁})`. -/
def IsClassicalSuperop {N₁ N₂ : Type} (E : Superop N₁ N₂) : Prop :=
  ∃ F : N₁ → PMF N₂, ∀ ρ : Op N₁, IsDensity ρ → E ρ = classicalSuperop F ρ

/-- p. 10: `E_class : ρ ↦ Σ_x ⟨x|ρ|x⟩ |x⟩⟨x|`. -/
def Eclass {N : Type} : Superop N N := classicalSuperop (fun x => PMF.pure x)

/-- Conjugation `ρ ↦ U ρ U†` by an (infinite) matrix `U`. -/
def conjBy {N : Type} (U : Matrix N N ℂ) : Superop N N :=
  fun ρ x y => ∑' a : N, ∑' b : N, U x a * ρ a b * star (U y b)

/-! ### The local registers of a machine (p. 11) -/

/-- Basis labels of `H_state ⊗ H_class ⊗ H_quant`, each `ℂ^{{0,1}*}`: (state, class, quant). -/
abbrev Idx3 := Str × Str × Str

/-- Measure `H_class` (outcome `x`) and initialize it with `g x`; `H_state` and `H_quant` are not
touched (the forwarding operation of corruption parties, dummy parties and the dummy adversary,
pp. 12-14). -/
def classRewrite (g : Str → Str) : Superop Idx3 Idx3 :=
  fun ρ i j => ∑' x : Str,
    if g x = i.2.1 ∧ g x = j.2.1 then ρ (i.1, x, i.2.2) (j.1, x, j.2.2) else 0

/-- Measure `H_class` and keep only the outcomes in `S` (the corresponding block of the
pinching); used to split a machine's behaviour by the content of the incoming message. -/
def keepClass (S : Set Str) : Superop Idx3 Idx3 :=
  fun ρ i j => if i.2.1 = j.2.1 ∧ i.2.1 ∈ S then ρ i j else 0

end QuantumUC


