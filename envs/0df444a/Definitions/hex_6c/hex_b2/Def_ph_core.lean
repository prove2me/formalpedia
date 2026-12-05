-- Prove2me | Definitions.hex_6c.hex_b2.Def_ph_core
-- name    : ph_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T10:51:35.964004+00:00
-- url     : https://prove2.me/theorems/6cb25848-8e04-5322-a80e-c7c5166aa722
-- title:
--   Paris-Harrington core: strengthened finite Ramsey colorings, homogeneous and relatively large sets, the PH principle, the PH function, and the logical layer (PA, Z₂, provably recursive)
-- statement:
--   # Definition bundle `ph_core` — the Paris-Harrington theorem
--
--   **Source** (verbatim, MathWorld — *Paris-Harrington Theorem*, E. W. Weisstein, with contributions by Andrey I. Bovykin):
--
--   > "The Paris-Harrington theorem is a strengthening of the finite Ramsey's theorem by
--   > requiring that the homogeneous set be large enough so that [its cardinality is at
--   > least its least element]. Clearly, the statement can be expressed in the first-order
--   > language of arithmetic. It is easily provable in the second-order arithmetic, but is
--   > unprovable in first-order Peano arithmetic (Paris and Harrington 1977; Borwein and
--   > Bailey 2003, p. 34)."
--
--   > "It also follows that the function [PH] such that for any colouring of n-tuples of
--   > [the naturals] into k colors there is a subset [H] of [N] of size [≥ min H] which is
--   > relatively large … eventually dominates every function provably recursive in Peano
--   > arithmetic."
--
--   > "Later, another approach to proving unprovability of the theorem using ordinals was
--   > introduced by J. Ketonen and R. Solovay."
--
--   All definitions live in namespace `ParisHarrington` with `set_option autoImplicit false`.
--
--   ## The combinatorial layer — the strengthened finite Ramsey theorem
--
--   - `Coloring n k N : Type := {s : Finset (Fin N) // s.card = n} → Fin k` — a $k$-coloring of the $n$-element subsets of $\{0,\dots,N-1\}$.
--   - `HomogeneousOn c H : Prop := ∃ i : Fin k, ∀ s : Finset (Fin N), ↑s ⊆ H → ∀ h : s.card = n, c ⟨s, h⟩ = i` — $H$ is *homogeneous* for $c$: all $n$-element subsets of $H$ share one color $i$.
--   - `RelativelyLarge {N} (H : Finset (Fin N)) : Prop := ∃ m : Fin N, m ∈ H ∧ (∀ y ∈ H, m.val ≤ y.val) ∧ H.card ≥ m.val` — $H$ is *relatively large*: $\lvert H\rvert \ge \min H$. This is exactly the MathWorld strengthening clause: "requiring that the homogeneous set be large enough so that [its cardinality is at least its least element]".
--   - `PHAt n k m N : Prop := ∀ c : Coloring n k N, ∃ H : Finset (Fin N), n ≤ H.card ∧ m ≤ H.card ∧ RelativelyLarge H ∧ HomogeneousOn c H` — the strengthened Ramsey property at bound $N$: every coloring admits a homogeneous, relatively large $H$ with at least $n$ and at least $m$ elements.
--   - `PHPrinciple : Prop := ∀ n k m : ℕ, 0 < n → 0 < k → ∃ N, PHAt n k m N` — **the Paris-Harrington principle**, the strengthened finite Ramsey theorem.
--
--   ## The infinite-Ramsey layer — the hypothesis shape for the truth of PH
--
--   - `NatColoring n k : Type := {s : Finset ℕ // s.card = n} → Fin k` — a $k$-coloring of all $n$-element subsets of $\mathbb{N}$.
--   - `SetHomogeneousOn c T : Prop := ∃ i : Fin k, ∀ s : Finset ℕ, ↑s ⊆ T → ∀ h : s.card = n, c ⟨s, h⟩ = i` — the infinite set $T$ is homogeneous for $c$.  This matches the statement shape of the platform's **proved** theorem `infinite_ramsey` (`∃ N ⊆ M, N.Infinite ∧ ∃ col, ∀ t : Finset ℕ, ↑t ⊆ N → t.card = r → c t = col`), which is the reference for milestones 1–2.
--
--   ## The growth layer
--
--   - `PHFun n k m : ℕ := sInf {N : ℕ | PHAt n k m N}` — the least Paris-Harrington bound (MathWorld: "the function such that for any colouring of n-tuples … there is a subset … which is relatively large"); noncomputable, via `sInf`.
--   - `PHDiag x := PHFun x 2 x` — the diagonal Paris-Harrington function, whose growth rate expresses the unprovability.
--   - `FastGrowingEps0 : ℕ → ℕ` — opaque; the $\varepsilon_0$-th Wainer/Schwichtenberg fast-growing function, the calibrating hierarchy of Ketonen–Solovay (1989).
--
--   ## The logical layer — opaque predicates (house style of the published `PvsNPInd` bundle)
--
--   Mathlib (v4.33.1) has no first-order proof theory, so provability notions are opaque
--   predicates with documented intended meaning:
--
--   - `ProvableInPA : Prop → Prop` — provability in first-order Peano arithmetic.
--   - `ProvableInZ2 : Prop → Prop` — provability in second-order arithmetic $Z_2$ ("easily provable in the second-order arithmetic").
--   - `ProvablyRecursivePA : (ℕ → ℕ) → Prop` — the PA-provably recursive (provably total) functions.
--   - `PHSentence : Prop` — the first-order arithmetization of PH ("Clearly, the statement can be expressed in the first-order language of arithmetic"); its intended meaning is fixed by the bridge `PHSentence ↔ PHPrinciple`, carried by the goal theorem as hypothesis `hArith`.
--
--   Modeling conventions: colorings act on `Finset`s (the platform reference
--   `infinite_ramsey` is stated on `Finset ℕ` and `Finset (Fin N)` subobjects), and
--   relative largeness is $|H| \ge \min H$, the standard reading of the strengthened
--   theorem's "at least $\min(H)$ elements" clause.
-- source:
--   Eric W. Weisstein, "Paris-Harrington Theorem," MathWorld — A Wolfram Web Resource, https://mathworld.wolfram.com/Paris-HarringtonTheorem.html; Paris & Harrington 1977, Handbook of Mathematical Logic, pp. 1133-1142; Ketonen & Solovay, "Rapidly growing Ramsey bounds" (1989)

import Mathlib

set_option autoImplicit false

/-!
# Paris-Harrington theorem — core definitions

Source: Eric W. Weisstein, "Paris-Harrington Theorem," *MathWorld — A Wolfram Web
Resource*, https://mathworld.wolfram.com/Paris-HarringtonTheorem.html (with
contributions by Andrey I. Bovykin).  Verbatim:

> "The Paris-Harrington theorem is a strengthening of the finite Ramsey's theorem by
> requiring that the homogeneous set be large enough so that [its cardinality is at
> least its least element].  Clearly, the statement can be expressed in the first-order
> language of arithmetic.  It is easily provable in the second-order arithmetic, but is
> unprovable in first-order Peano arithmetic (Paris and Harrington 1977; Borwein and
> Bailey 2003, p. 34)."

> "It also follows that the function [PH] such that for any colouring of n-tuples of
> [the naturals] into k colors there is a subset ... which is relatively large ...
> eventually dominates every function provably recursive in Peano arithmetic."

> "Later, another approach to proving unprovability of the theorem using ordinals was
> introduced by J. Ketonen and R. Solovay."

This bundle, in namespace `ParisHarrington`, formalizes:

* the **combinatorial layer**: `Coloring`, `HomogeneousOn`, `RelativelyLarge`,
  `PHAt`, `PHPrinciple` — the strengthened finite Ramsey theorem (homogeneous set
  with at least `n`, `m`, and `min H` elements);
* the **infinite-Ramsey layer**: `NatColoring`, `SetHomogeneousOn` — the hypothesis
  shape through which the truth of PH follows from the infinite Ramsey theorem
  (the platform's proved theorem `infinite_ramsey`);
* the **growth layer**: `PHFun` (the least Paris-Harrington bound), `PHDiag`;
* the **logical layer** (house style of the published `PvsNPInd` bundle): the opaque
  predicates `ProvableInPA` (first-order Peano arithmetic), `ProvableInZ2` (second-order
  arithmetic), `ProvablyRecursivePA` (PA-provably recursive functions), and
  `PHSentence` (the first-order arithmetization of PH), whose intended extensions are
  fixed by Paris-Harrington 1977 and Ketonen-Solovay 1989.
-/

namespace ParisHarrington

/-! ### The combinatorial layer: the strengthened finite Ramsey theorem -/

/-- A `k`-coloring of the `n`-element subsets of `{0, …, N-1}`, as a function on
`n`-element `Finset`s of `Fin N`. -/
def Coloring (n k N : ℕ) : Type := {s : Finset (Fin N) // s.card = n} → Fin k

/-- The set `H` is *homogeneous* for the coloring `c`: all `n`-element subsets of `H`
have one common color. -/
def HomogeneousOn {n k N : ℕ} (c : Coloring n k N) (H : Finset (Fin N)) : Prop :=
  ∃ i : Fin k, ∀ s : Finset (Fin N), ↑s ⊆ H → ∀ h : s.card = n, c ⟨s, h⟩ = i

/-- The set `H` is *relatively large*: its cardinality is at least its least element
(MathWorld: "requiring that the homogeneous set be large enough"; the strengthened
Ramsey theorem asks for "a set `H` of at least `n`, `m`, and `min(H)` elements"). -/
def RelativelyLarge {N : ℕ} (H : Finset (Fin N)) : Prop :=
  ∃ m : Fin N, m ∈ H ∧ (∀ y ∈ H, m.val ≤ y.val) ∧ H.card ≥ m.val

/-- The Paris-Harrington property at parameters `(n, k, m)` and bound `N`: every
`k`-coloring of the `n`-element subsets of `{0, …, N-1}` admits a homogeneous,
relatively large `H` with at least `n` and at least `m` elements. -/
def PHAt (n k m N : ℕ) : Prop :=
  ∀ c : Coloring n k N, ∃ H : Finset (Fin N),
    n ≤ H.card ∧ m ≤ H.card ∧ RelativelyLarge H ∧ HomogeneousOn c H

/-- **The Paris-Harrington principle** — the strengthened finite Ramsey theorem
(Paris & Harrington 1977): for all `n, k, m` (with `n, k ≥ 1`) there is an `N` such
that `PHAt n k m N` holds.  True (provable in second-order arithmetic), but unprovable
in first-order Peano arithmetic. -/
def PHPrinciple : Prop := ∀ n k m : ℕ, 0 < n → 0 < k → ∃ N, PHAt n k m N

/-! ### The infinite-Ramsey layer -/

/-- A `k`-coloring of the `n`-element subsets of `ℕ`. -/
def NatColoring (n k : ℕ) : Type := {s : Finset ℕ // s.card = n} → Fin k

/-- The infinite set `T` is *homogeneous* for the coloring `c`: all `n`-element
subsets of `T` have one common color. -/
def SetHomogeneousOn {n k : ℕ} (c : NatColoring n k) (T : Set ℕ) : Prop :=
  ∃ i : Fin k, ∀ s : Finset ℕ, ↑s ⊆ T → ∀ h : s.card = n, c ⟨s, h⟩ = i

/-! ### The growth layer -/

/-- The Paris-Harrington function at parameters `(n, k, m)`: the least `N` with
`PHAt n k m N` (MathWorld: "the function such that for any colouring of n-tuples ...
there is a subset ... which is relatively large"). -/
noncomputable def PHFun (n k m : ℕ) : ℕ := sInf {N : ℕ | PHAt n k m N}

/-- The diagonal Paris-Harrington function `x ↦ PHFun x 2 x`, the growth rate whose
eventual domination of every PA-provably-recursive function expresses the
unprovability (Ketonen-Solovay). -/
noncomputable def PHDiag (x : ℕ) : ℕ := PHFun x 2 x

/-- The `ε₀`-th function of the fast-growing (Wainer/Schwichtenberg) hierarchy, the
hierarchy that calibrates the PA-provably-recursive functions (Ketonen & Solovay,
"Rapidly growing Ramsey bounds", 1989).  Opaque in the house style of this bundle: it
enters milestone 4 only through the two eventual-domination bridging hypotheses
`hClassify` and `hEps0Dom`. -/
opaque FastGrowingEps0 : ℕ → ℕ

/-! ### The logical layer -/

/-- Provability in first-order Peano arithmetic, the theory `PA` of Paris & Harrington
(1977), "A Mathematical Incompleteness in Peano Arithmetic", Handbook of Mathematical
Logic, pp. 1133-1142.  Opaque predicate in the house style of the published `PvsNPInd`
bundle: only its documented interaction is used — `ProvableInPA φ` for the first-order
sentence `PHSentence` is exactly what Paris-Harrington showed to fail. -/
opaque ProvableInPA : Prop → Prop

/-- Provability in second-order arithmetic `Z₂` (MathWorld: "easily provable in the
second-order arithmetic"). -/
opaque ProvableInZ2 : Prop → Prop

/-- The PA-provably recursive (provably total) functions — the functions whose totality
PA can prove, per Ketonen & Solovay, "Rapidly growing Ramsey bounds" (1989).  MathWorld:
the Paris-Harrington function "eventually dominates every function provably recursive in
Peano arithmetic". -/
opaque ProvablyRecursivePA : (ℕ → ℕ) → Prop

/-- The first-order arithmetization of the Paris-Harrington principle (MathWorld:
"Clearly, the statement can be expressed in the first-order language of arithmetic").
Its intended meaning is fixed by the equivalence `PHSentence ↔ PHPrinciple`, which
milestones carry as the bridging hypothesis `hArith`. -/
opaque PHSentence : Prop

end ParisHarrington


