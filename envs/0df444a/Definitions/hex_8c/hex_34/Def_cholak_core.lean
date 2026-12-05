-- Prove2me | Definitions.hex_8c.hex_34.Def_cholak_core
-- name    : cholak_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T11:45:11.447649+00:00
-- url     : https://prove2.me/theorems/8c3462f0-543a-5d7c-8477-7176f349bf36
-- title:
--   The second-order model 𝒩 of Cholak 2026: the Arith first-order part (P⁻ + bounding consequences of F), finiteness in 𝒩, the Ramsey/PHP/Weihrauch problems, and the c.e. layer
-- statement:
--   # Definition bundle — the second-order model $\mathcal N$ and the paper's problems
--
--   Verbatim (§1.1):
--
--   > "Our intended domain of discourse is a second-order model of arithmetic,
--   > $\mathcal N = (\mathbb N, \mathcal P, +, \times, <, 0, 1)$, where
--   > $\mathcal P \subseteq 2^{\mathbb N}$ (a family of subsets of $\mathbb N$). …
--   > Elements of $\mathcal N$ will be called *integers*, and elements $X \in \mathcal P$
--   > will be called *sets*."
--
--   Verbatim (§1.1): "A set $X$ in $\mathcal N$ is finite iff there is an integer $n$
--   such that for all $x \in X$, $x \leq n$."
--
--   **Modeling.** The first-order part of $\mathcal N$ is the class
--   `Cholak2026.Arith M`: `[Semiring M, LinearOrder M]` (the language of $P^-$ is
--   $+, \times, <, 0, 1$) with explicit fields recording the order–arithmetic facts of
--   $P^-$ ($0 \neq 1$, $0 \leq 1$, strict monotonicity of addition, discreteness: every
--   integer is $0$ or a successor) and the consequences of the fragment
--   $F = RCA_0^*$ the paper's proofs use:
--
--   * `Definable` (opaque) — "$g$ is an arithmetically definable function of $\mathcal N$"
--     ($\Delta^0_1$-definable with set parameters); `definable_of_isSig` records that the
--     $\Sigma^0_m$-definable colorings of §1.3 are definable.
--   * `image_bounded` — a definable total function sends $\{c \mid c < k\}$ to a bounded
--     set (a theorem of $F$ via $B\Sigma^0_1$).
--   * `injective_bounded` — a definable injection of $X$ into a bounded range forces $X$
--     bounded (the finite pigeonhole principle for definable functions, again via
--     $B\Sigma^0_1$); this is exactly what rules out color-0 homogeneous sets in
--     Theorems 4 and 5.
--   * `D0 : (M → M → M → M → Prop) → Prop` and `D03` (opaque) — the $\Delta^0_0$ matrix
--     classes over which the bounding schemes $B\Sigma^0_n$ of §1.2 range ($\theta$ in
--     the variables $(i, b, a, c)$, resp. the c.e. stage relations in $(i, x, s)$ of
--     §1.5).
--
--   The second-order part is `Set M`. `NFinite X := ∃ b, ∀ x ∈ X, x ≤ b` is the quoted
--   notion of finiteness in $\mathcal N$; `NInfinite`, `Cofinite` and `Incr` (the
--   increasing tuples of $[X]^m$) are derived. The problems:
--
--   * `PHPInstance/PHPSolution/InfinitePHP` — the Infinite Pigeonhole Principle
--     $RT^1_{<\infty}$ of §1.3 (solution convention: return an infinite subset of a
--     single color class).
--   * `RT2Instance/RT2Solution/Stable2/SRT2USol` — $RT^2_k$, $RT^2_{<\infty}$ and
--     stability ("A $k$-coloring $C(x,s)$ is stable if $\lim_s C(x,s)$ exists").
--   * `RainbowInstance/RainbowSolution` — Rainbow Pigeonhole of §3: "if we color
--     infinitely many pigeons using a coloring $C_0$ such that each color is used only
--     finitely often", a solution witnesses "there are infinitely many colors used".
--   * `FiniteUnionFinite`, `BSig02`, `CofiniteInterCofinite`, `BSig03` — the
--     first-order statements of Theorems 3 and 6, transcribed from Equations (1), (3)
--     and the bracketed $B\Sigma^0_3$ occurrence of the proof of Theorem 6.
--   * `IsCe`, `CeFamily` (with its $\Delta^0_0$ stage relation `phi` and
--     `W i x ↔ ∃ s, phi i x s`), `FICFInstance/FICFSolution` — the c.e. layer of §1.5
--     and §5 ("The c.e. sets are the $\Sigma^0_1$-definable sets in $\mathcal N$").
--   * `SigPHPInstance`, `RTNInstance`, `RTNSolution` — the relativized layer of §6.2
--     (colorings of $[X]^{m+1}$ via `Incr`).
--
--   The $\Delta^0_1$-definable functionals are captured syntactically by the inductive
--   predicates `Func2` (with constructor `pairEq`: the pair-equality coloring
--   "$\Phi(C_0)(x,y) = 1$ if $C_0(x) = C_0(y)$, and $0$ otherwise" of Theorems 4 and 5)
--   and `FuncSetSol` (with constructor `imageOn`: "from $H_1$ and $C_0$, one can compute
--   infinitely many colors" — the colors used on a set). The general Turing functionals
--   of Theorems 7 and 10 are the opaque marker `Functional`.
--
--   **Definability markers.** Mathlib has no arithmetic hierarchy, so `IsSig`, `IsSig2`,
--   `IsSigN`, `Functional`, `IsCe`, `Definable`, `D0`, `D03` are opaque predicates whose
--   intended meaning is documented here and in the docstrings; all mathematical content
--   of the proved milestones is carried by the order/bounding fields, which are honest
--   hypotheses.
-- source:
--   Peter Cholak, "Ramsey theory and bounding in arithmetic," Bulletin of Symbolic Logic, FirstView (2026), pp. 1-15, https://doi.org/10.1017/bsl.2026.10166 (§1.1-§1.5, §2-§6.2: the model 𝒩 = (ℕ, 𝒫, +, ×, <, 0, 1) of the fragment F = RCA₀*, Definition 2, §1.3 problems, Equation (1))

import Mathlib

set_option autoImplicit false

/-!
# Cholak 2026 — core definitions: Ramsey theory and bounding in arithmetic

Framework of Peter Cholak, "Ramsey theory and bounding in arithmetic",
Bulletin of Symbolic Logic (FirstView, 2026), DOI 10.1017/bsl.2026.10166.

The paper works inside a (possibly nonstandard) second-order model
`𝒩 = (N, 𝒫, +, ×, <, 0, 1)` of a fragment `F` of true second-order arithmetic;
`F` is `RCA₀*` = `P⁻ + IΔ₀⁰ + "exponentiation is total" + Δ⁰₁-CA` (§1.1).
Modeling conventions (documented in the mission description):

* The first-order part of `𝒩` is modeled by `Cholak2026.Arith M`: a discretely
  ordered semiring (a model of `P⁻`) together with the specific consequences of
  `F` used by the paper's proofs (definable functions respect boundedness).
* The second-order part is modeled by `Set M`; "the set `X` is finite in `𝒩`"
  (the paper: "`X` is finite iff there is an integer `n` such that for all
  `x ∈ X`, `x ≤ n`") is `Cholak2026.NFinite X`, i.e. boundedness in `M`.
* Definability side conditions — "Σ⁰ₘ-definable coloring", "Δ⁰₀ matrix",
  "c.e. family", "Turing functional" — are opaque markers carrying the documented
  meaning, since Mathlib has no arithmetic hierarchy.
* Pair colorings `C(x, s)` are modeled by binary functions `M → M → M`
  (the paper's `C(x,s)`); colorings of `[X]^(m+1)` in §6.2 by functions on
  strictly increasing `(m+1)`-tuples (`Cholak2026.Incr`).
-/

namespace Cholak2026

universe u
universe w

open Classical

/-- Opaque marker: `C` is a Σ⁰`m`-definable function of `𝒩` (its graph is defined by
a Σ⁰`m` formula of the language of arithmetic with set parameters from `𝒫`).
`m = 1` covers the Σ⁰₁-definable colorings of §1.3; `m` is a meta-level natural.
Introduced as an opaque predicate because Mathlib has no arithmetic hierarchy. -/
opaque IsSig {M : Type u} (m : ℕ) (C : M → M) : Prop

/-- Opaque marker: `C` is a Σ⁰`m`-definable pair coloring of `𝒩` (the paper's
`k`-coloring `C(x,s)` of pairs). -/
opaque IsSig2 {M : Type u} (m : ℕ) (C : M → M → M) : Prop

/-- Opaque marker: `C` is a Σ⁰`m`-definable coloring of `k`-tuples of `𝒩`
(represented by functions on `Fin k → M`); used in §6.2 for the colorings of
`[X]^(m+1)` produced by the forward functional of Theorem 10. -/
opaque IsSigN {M : Type u} (k m : ℕ) (C : (Fin k → M) → M) : Prop

/-- Opaque marker: `Φ` is a Δ⁰₁-definable Turing functional, total on all reasonable
oracles (sets) from `𝒫` — the last bullet of Definition 2 of the paper. -/
opaque Functional {α : Type w} {β : Type w} (Φ : α → β) : Prop

/-- Opaque marker: `W` is a (coded) family of c.e. subsets of `𝒩` — the relation
`(i, x) ↦ x ∈ Wᵢ` is Σ⁰₁-definable in `𝒩` (§1.5: "The c.e. sets are the Σ⁰₁-definable
sets in `𝒩`"). -/
opaque IsCe {M : Type u} (W : M → M → Prop) : Prop

/-- The first-order part of `𝒩`: a discretely ordered semiring (a model of `P⁻`, the
language of which is `+, ×, <, 0, 1`) equipped with the consequences of the fragment
`F` that the paper's proofs use. The order–addition interaction and `0 ≠ 1` are
recorded as explicit fields (the unbundled ordered-semiring facts of `P⁻`). -/
class Arith (M : Type u) extends Semiring M, LinearOrder M where
  /-- `0 ≠ 1` (nontriviality). -/
  zero_ne_one' : (0 : M) ≠ 1
  /-- `0 ≤ 1`. -/
  zero_le_one' : (0 : M) ≤ 1
  /-- Addition is strictly monotone. -/
  add_lt_add_left' : ∀ a b c : M, a < b → c + a < c + b
  /-- Discreteness: every element of `𝒩` is `0` or a successor. -/
  discrete : ∀ x : M, x = 0 ∨ ∃ y : M, x = y + 1
  /-- `g` is an arithmetically definable function of `𝒩` (Δ⁰₁-definable, with set
  parameters). Σ⁰ₘ-definable colorings are definable (`definable_of_isSig`). -/
  Definable : (M → M) → Prop
  /-- Every Σ⁰ₘ-definable function is definable (Σ⁰ₘ ⊆ Δ⁰₁-definable for `m ≥ 1`
  once the graph is functional, which is the case for the paper's colorings). -/
  definable_of_isSig : ∀ (m : ℕ) (C : M → M), IsSig m C → Definable C
  /-- A definable total function sends the bounded set `{c | c < k}` to a bounded
  set. A theorem of `F` (BΣ⁰₁ is provable in `P⁻ + IΔ₀ + exp`). -/
  image_bounded : ∀ ⦃g : M → M⦄, Definable g → ∀ k : M, ∃ b : M, ∀ c < k, g c ≤ b
  /-- Contrapositive of the finite pigeonhole principle for definable functions: a
  definable injection of `X` into a bounded range forces `X` itself bounded.
  A theorem of `F` (again via BΣ⁰₁). -/
  injective_bounded : ∀ ⦃g : M → M⦄, Definable g → ∀ X : Set M, ∀ k : M,
      (∀ x ∈ X, g x < k) → (∀ ⦃x y⦄, x ∈ X → y ∈ X → g x = g y → x = y) →
      ∃ b : M, ∀ x ∈ X, x ≤ b
  /-- `θ` is given by a Δ⁰₀ (bounded) formula of the language of arithmetic with
  set parameters, in the four number variables `(i, b, a, c)` — the matrix class
  over which the bounding schemes `BΣ⁰ₙ` of §1.2 range. -/
  D0 : (M → M → M → M → Prop) → Prop
  /-- The Δ⁰₀ class in the three number variables `(i, x, s)`, used for the stage
  relations of c.e. families (§1.5). -/
  D03 : (M → M → M → Prop) → Prop

/-- `X` is finite in `𝒩`: bounded above by an integer of `𝒩` (§1.1: "A set `X` in `𝒩`
is finite iff there is an integer `n` such that for all `x ∈ X`, `x ≤ n`"). -/
def NFinite {M : Type u} [Arith M] (X : Set M) : Prop := ∃ b : M, ∀ x ∈ X, x ≤ b

/-- `X` is infinite in `𝒩` (the paper's "`𝒩`-infinite"): not finite in `𝒩`,
i.e. unbounded in `M`. -/
def NInfinite {M : Type u} [Arith M] (X : Set M) : Prop := ¬ NFinite X

/-- `A` is cofinite in `𝒩`: its complement is finite in `𝒩`, i.e. all integers of `𝒩`
above some bound belong to `A` (§1.5: `COF = {e | Wₑ is cofinite} = {e | ∃k ∀x>k ∃s
(x ∈ W_{e,s})}`). -/
def Cofinite {M : Type u} [Arith M] (A : Set M) : Prop := ∃ k : M, ∀ x : M, k < x → x ∈ A

/-- A strictly increasing tuple of elements of `X` — an element of `[X]^m`
(§1.3: `[X]^n = {Y ⊂ X | |Y| = n}`, `m` a meta-level natural). -/
def Incr {M : Type u} [Arith M] (X : Set M) (m : ℕ) (t : Fin m → M) : Prop :=
  (∀ i, t i ∈ X) ∧ ∀ i j : Fin m, (i : ℕ) < (j : ℕ) → t i < t j

/-! ### Basic lemmas about the ordered-semiring structure of `𝒩` -/

theorem zero_lt_one_arith {M : Type u} [Arith M] : (0 : M) < 1 :=
  lt_of_le_of_ne Arith.zero_le_one' Arith.zero_ne_one'

/-- `1 < 2`, i.e. `(1:M) + 1` is above `1`. -/
theorem one_lt_two_arith {M : Type u} [Arith M] : (1 : M) < 2 := by
  have h2 : (2 : M) = 1 + 1 := by norm_num
  rw [h2]
  have h1 : (0 : M) + 1 < 1 + 1 := by
    rw [add_comm]
    exact Arith.add_lt_add_left' 0 1 1 zero_lt_one_arith
  simpa using h1

/-- `x < x + 1` for every integer of `𝒩`. -/
theorem lt_succ_self_arith {M : Type u} [Arith M] (x : M) : x < x + 1 := by
  have h : x + 0 < x + 1 := Arith.add_lt_add_left' 0 1 x zero_lt_one_arith
  simpa using h

/-! ### Basic lemmas about finiteness in `𝒩` -/

/-- `𝒩`-finiteness is preserved under subsets. -/
theorem nfinite_sub {M : Type u} [Arith M] {X Y : Set M} (h : Y ⊆ X) (hX : NFinite X) :
    NFinite Y := by
  obtain ⟨b, hb⟩ := hX
  exact ⟨b, fun x hx => hb x (h hx)⟩

theorem nfinite_empty {M : Type u} [Arith M] : NFinite (∅ : Set M) :=
  ⟨0, by simp⟩

/-- An `𝒩`-infinite set has elements above every bound of `𝒩`. -/
theorem ninfinite_exists_gt {M : Type u} [Arith M] {X : Set M} (hX : NInfinite X) (n : M) :
    ∃ x ∈ X, n < x := by
  by_contra h
  exact hX ⟨n, fun x hx => le_of_not_gt fun hx' => h ⟨x, hx, hx'⟩⟩

/-- An `𝒩`-infinite set is nonempty. -/
theorem ninfinite_nonempty {M : Type u} [Arith M] {X : Set M} (hX : NInfinite X) :
    X.Nonempty := by
  by_contra h
  exact hX ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩

/-- Helper: the increasing pair `[a, b]` with `a < b`, both in `X`. -/
theorem incr_two {M : Type u} [Arith M] {X : Set M} {a b : M} (ha : a ∈ X) (hb : b ∈ X)
    (hab : a < b) : Incr X 2 ![a, b] := by
  constructor
  · intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
  · rintro i j hij
    fin_cases i
    · fin_cases j
      · simp at hij
      · simpa using hab
    · fin_cases j
      · simp at hij
      · simp at hij

/-- Helper: the increasing pair `[min a b, max a b]` for two distinct elements of `X`. -/
theorem incr_pair_mem {M : Type u} [Arith M] {X : Set M} {a b : M} (ha : a ∈ X)
    (hb : b ∈ X) (hab : a ≠ b) :
    Incr X 2 ![min a b, max a b] := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact incr_two ha hb h
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    exact incr_two hb ha h

/-- Helper: for two elements of `X`, both `min` and `max` lie in `X`. -/
theorem min_mem {M : Type u} [Arith M] {X : Set M} {x y : M} (hx : x ∈ X) (hy : y ∈ X) :
    min x y ∈ X ∧ max x y ∈ X := by
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact ⟨hx, hy⟩
  · rw [min_eq_right hle, max_eq_left hle]
    exact ⟨hy, hx⟩

/-! ### The principles and problems of the paper -/

/-- Instance predicate of the Infinite Pigeonhole Principle `RT¹<∞` (§1.3): `C₀` is a
Σ⁰₁-definable (partial) coloring, `X` is an `𝒩`-infinite subset of its domain, and all
values are below `k`. Partial colorings are modeled by total functions together with
the domain `X` on which they are used; "X is an infinite subset of the domain of C"
is thereby witnessed by `X` itself. -/
def PHPInstance {M : Type u} [Arith M] (C₀ : M → M) (k : M) (X : Set M) : Prop :=
  IsSig 1 C₀ ∧ NInfinite X ∧ ∀ x ∈ X, C₀ x < k

/-- Solution predicate of the Infinite Pigeonhole Principle in the "return an infinite
subset of a single color class" convention of Theorem 4. -/
def PHPSolution {M : Type u} [Arith M] (C₀ : M → M) (k : M) (X S : Set M) : Prop :=
  S ⊆ X ∧ NInfinite S ∧ ∃ c < k, ∀ x ∈ S, C₀ x = c

/-- The Infinite Pigeonhole Principle `RT¹<∞` (§1.3): every Σ⁰₁-definable coloring of
an `𝒩`-infinite domain into `k` color classes has an `𝒩`-infinite color class. -/
def InfinitePHP (M : Type u) [Arith M] : Prop :=
  ∀ (C₀ : M → M) (k : M) (X : Set M), PHPInstance C₀ k X →
    ∃ c < k, NInfinite {x ∈ X | C₀ x = c}

/-- Instance predicate of `RT²ₖ` / `RT²<∞` (§1.3): a definable `k`-coloring `C(x, s)`
of the pairs of an `𝒩`-infinite set `X` (pairs are read in increasing order `x < s`). -/
def RT2Instance {M : Type u} [Arith M] (C : M → M → M) (k : M) (X : Set M) : Prop :=
  IsSig2 1 C ∧ NInfinite X ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → C x y < k

/-- Solution predicate of `RT²ₖ`: an `𝒩`-infinite homogeneous subset of `X`
(the coloring is constant on the pairs of `S`). -/
def RT2Solution {M : Type u} [Arith M] (C : M → M → M) (X S : Set M) : Prop :=
  S ⊆ X ∧ NInfinite S ∧
    ∀ x y u v : M, x < y → u < v → x ∈ S → y ∈ S → u ∈ S → v ∈ S → C x y = C u v

/-- Stability of a pair coloring on `X` (§1.3: "A `k`-coloring `C(x,s)` is stable if
`limₛ C(x,s)` exists"): for every `x ∈ X` the color is constant from some stage `y`
of `𝒩` onwards. -/
def Stable2 {M : Type u} [Arith M] (C : M → M → M) (X : Set M) : Prop :=
  ∀ x ∈ X, ∃ c y : M, ∀ s ∈ X, x < s → y < s → C x s = c

/-- Instance-solution predicate of `SRT²<∞` (stable colorings, any finite number of
colors), §1.3 and §5. -/
def SRT2USol {M : Type u} [Arith M] (C : M → M → M) (k : M) (X S : Set M) : Prop :=
  Stable2 C X ∧ RT2Instance C k X ∧ RT2Solution C X S

/-- Instance of Rainbow Pigeonhole (§3): a Σ⁰₁-definable coloring of an `𝒩`-infinite
domain `X` in which every color is used only `𝒩`-finitely often ("if we color
infinitely many pigeons using a coloring `C₀` such that each color is used only
finitely often"). -/
def RainbowInstance {M : Type u} [Arith M] (C₀ : M → M) (X : Set M) : Prop :=
  IsSig 1 C₀ ∧ NInfinite X ∧ ∀ c : M, NFinite {x ∈ X | C₀ x = c}

/-- Solution of Rainbow Pigeonhole (§3): "there are infinitely many colors used". -/
def RainbowSolution {M : Type u} [Arith M] (C₀ : M → M) (X S : Set M) : Prop :=
  NInfinite S ∧ ∀ c ∈ S, ∃ x ∈ X, C₀ x = c

/-- The Δ⁰₁-definable functionals from number colorings to pair colorings used in the
paper: the syntactic class containing the pair-equality coloring of Theorems 4 and 5
("We define the coloring `Φ(C₀)` on `[X]²` by setting `Φ(C₀)(x,y) = 1` if `C₀(x)=C₀(y)`
and `0` otherwise"). -/
inductive Func2 (M : Type u) [Arith M] : ((M → M) → M → M → M) → Prop where
  /-- The pair-equality coloring of Theorems 4 and 5. -/
  | pairEq : Func2 M (fun C₀ x y => if C₀ x = C₀ y then 1 else 0)

/-- The Δ⁰₁-definable functionals from (oracle coloring, set solution) to sets, used
in Theorem 5: the colors used on a set ("from `H₁` and `C₀`, one can compute infinitely
many colors"). -/
inductive FuncSetSol (M : Type u) [Arith M] : ((M → M) → Set M → Set M) → Prop where
  /-- The set of colors used on `S`. -/
  | imageOn : FuncSetSol M (fun C₀ S => {c | ∃ x ∈ S, C₀ x = c})

/-! ### The first-order statements: c.e. sets and bounding schemes -/

/-- Theorem 3(a): "Every finite union of finite c.e. sets is finite." -/
def FiniteUnionFinite (M : Type u) [Arith M] : Prop :=
  ∀ (W : M → M → Prop), IsCe W → ∀ n : M,
      (∀ i < n, NFinite {x | W i x}) → NFinite {x | ∃ i < n, W i x}

/-- `BΣ⁰₂` in `𝒩`: the bounding scheme of §1.2, Equation (1), restricted to Σ⁰₂
formulas `∃a ∀c θ(i, b, a, c)` with Δ⁰₀ matrix `θ`:
`∀i<n ∃bᵢ [∃a∀c θ(i,bᵢ,a,c)] ⇒ ∃b ∀i<n ∃bᵢ<b [∃a∀c θ(i,bᵢ,a,c)]`. -/
def BSig02 (M : Type u) [Arith M] : Prop :=
  ∀ (θ : M → M → M → M → Prop), Arith.D0 θ → ∀ n : M,
      (∀ i < n, ∃ b : M, ∃ a : M, ∀ c : M, θ i b a c) →
      ∃ b : M, ∀ i < n, ∃ b' < b, ∃ a : M, ∀ c : M, θ i b' a c

/-- Theorem 6(a): "The intersection of finitely many cofinite c.e. sets is cofinite." -/
def CofiniteInterCofinite (M : Type u) [Arith M] : Prop :=
  ∀ (W : M → M → Prop), IsCe W → ∀ n : M,
      (∀ i < n, Cofinite {x | W i x}) → Cofinite {x | ∀ i < n, W i x}

/-- `BΣ⁰₃` in `𝒩`: the bounding scheme restricted to Σ⁰₃ statements in the shape used
in the proof of Theorem 6 (the bracketed property `∀x ∃s θ(i,b,x,s)` is Π⁰₂):
`∀i<n ∃bᵢ [∀x∃s θ(i,bᵢ,x,s)] ⇒ ∃b ∀i<n ∃bᵢ<b [∀x∃s θ(i,bᵢ,x,s)]`. -/
def BSig03 (M : Type u) [Arith M] : Prop :=
  ∀ (θ : M → M → M → M → Prop), Arith.D0 θ → ∀ n : M,
      (∀ i < n, ∃ b : M, ∀ x : M, ∃ s : M, θ i b x s) →
      ∃ b : M, ∀ i < n, ∃ b' < b, ∀ x : M, ∃ s : M, θ i b' x s

/-- A c.e. family with its Δ⁰₀ stage approximation (§1.5): `W i x ↔ ∃ s, phi i x s`
with `phi` a Δ⁰₀ matrix ("`x ∈ W_{e,s}` iff `∃t<s T(e,x,t)` ... is equivalent to a
Δ⁰₀ formula"). Monotonicity of the stage relation is not needed for the statements
and is not recorded. -/
structure CeFamily (M : Type u) [Arith M] where
  /-- membership in the `i`-th c.e. set -/
  W : M → M → Prop
  /-- the Δ⁰₀ stage relation -/
  phi : M → M → M → Prop
  /-- `phi` is Δ⁰₀ -/
  isD0 : Arith.D03 phi
  /-- `W` is enumerated by `phi` -/
  sound : ∀ i x, W i x ↔ ∃ s, phi i x s

/-- Instance of the problem FICF (§5): a c.e. family and a bound `n` such that the
intersection of the first `n` sets is **not** cofinite ("if the intersection of
finitely many c.e. sets is not cofinite, then one of the c.e. sets is not cofinite"). -/
def FICFInstance {M : Type u} [Arith M] (F : CeFamily M) (n : M) : Prop :=
  ¬ Cofinite {x | ∀ i < n, F.W i x}

/-- Solution of FICF (§5): "a solution `S` here is just an `e` such that `W_{f(e)}` is
not cofinite". -/
def FICFSolution {M : Type u} [Arith M] (F : CeFamily M) (n e : M) : Prop :=
  e < n ∧ ¬ Cofinite {x | F.W e x}

/-! ### The relativized layer of §6.2 -/

/-- Instance of the Infinite Σ⁰`m`-Pigeonhole Principle (§6.2): a Σ⁰`m`-definable
coloring with `𝒩`-infinite domain, values below `k`. -/
def SigPHPInstance {M : Type u} [Arith M] (m : ℕ) (C₀ : M → M) (k : M) (X : Set M) : Prop :=
  IsSig m C₀ ∧ NInfinite X ∧ ∀ x ∈ X, C₀ x < k

/-- Instance of `RT^{m+1}₂` (§6.2): a definable 2-coloring of the `(m+1)`-tuples of an
`𝒩`-infinite set. -/
def RTNInstance {M : Type u} [Arith M] (m : ℕ) (C : (Fin (m + 1) → M) → M) (X : Set M) : Prop :=
  IsSigN (m + 1) 1 C ∧ NInfinite X ∧ ∀ t, Incr X (m + 1) t → C t < 2

/-- Solution of `RT^{m+1}₂`: an `𝒩`-infinite homogeneous subset of `X`. -/
def RTNSolution {M : Type u} [Arith M] (m : ℕ) (C : (Fin (m + 1) → M) → M) (X S : Set M) : Prop :=
  S ⊆ X ∧ NInfinite S ∧
    ∀ s t : Fin (m + 1) → M, Incr S (m + 1) s → Incr S (m + 1) t → C s = C t

end Cholak2026


