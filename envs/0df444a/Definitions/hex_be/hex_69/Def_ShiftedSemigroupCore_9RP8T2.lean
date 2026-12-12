-- Prove2me | Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
-- name    : ShiftedSemigroupCore_9RP8T2
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T07:05:49.092485+00:00
-- url     : https://prove2.me/theorems/be69f0dd-0b88-5ba4-b662-d11d483850f0
-- title:
--   Core Lean 4 Definitions for Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups** (`ARR-2026-5G15HR2KWY9RP8T2`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ShiftedSemigroupCore.lean` ([AIRR.SCIENCE record `ARR-2026-5G15HR2KWY9RP8T2`](https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean (definitions)

/-!
# ShiftedSemigroupCore (Frontier F11 — Standalone Lean 4.36.0 Core)

Machine-checked core theorems for *Asymptotic Cohen--Macaulay Type Explosion,
Sharp Four-Generator Bounds, and Base-$d$ Hypercube Monomial Curves for Shifted
Numerical Semigroups*:

1. **Universal Homogenized Duality Involution (`Theorem 2.1(d)`):**
   Exact graded monoid isomorphism $\Phi(p, x) = (p, pc - x)$ between
   $\widehat{S}(A)$ and $\widehat{S}(\widetilde{A})$ and exact 1-to-1 bijection
   between 2D Rao-socle peaks $\operatorname{Peak}(A)$ and $\operatorname{Peak}(\widetilde{A})$.
2. **Universal Zero-Sum Prefix Reduction & Stabilization (`Theorem 2.1(a)`):**
   Pigeonhole zero-sum reduction in $\mathbb{Z}/c\mathbb{Z}$ proving that every
   list of at least $c$ integers in $\{1, \dots, c - 1\}$ has a non-empty
   contiguous sublist summing to $m \cdot c$ with $1 \le m < \text{sublist length}$,
   together with the exact quadratic stabilization cutoff $c^2 - 3c + 2$.
3. **Exact Four-Generator Peak-Residue Ceiling (`Theorem 3.1(b)`):**
   Pure additive proof that every 2D peak of $\widehat{S}(1, b, c)$ satisfies
   $s > m_c$, $v > m_b$, $r + u + 1 \le m_1$, and $r + u \le b - 2 \le c - 3$.
4. **Base-$d$ Hypercube Monomial Curve Theorems (`Theorem 4.1`):**
   - Geometric-sum identity $(d - 1)c + 1 = d^m$
   - Zero-gap interval filling $p \cdot (A_{m,d} \cup \{0\}) = [0, pc]$ for all $p \ge d - 1$
   - Exact discrete cube-shell type identity $((d - 2)c + 1 - (d - 1)^m) + c = d^m - (d - 1)^m$
   - First 4-generator ceiling breach at $m = 3, d \ge 5$: $d^3 - (d - 1)^3 > 2(d^2 + d + 1) - 3$
   - Unbounded diagonal type-to-span explosion: $2(d^d - (d - 1)^d) > (d - 1) c$ for all $d \ge 2$
5. **Universal Wilf Positivity Inequality (`Theorem 5.1(c)`):**
   Complete 3-case elementary proof of the exact Wilf margin inequality for all
   $m \ge 2$ and $d \ge 3$.
6. **Certified Kernel Witnesses:**
   Executable checks for $A_{2,4}$, $A_{3,3}$, $A_{3,4}$, $A_{3,5}$, $A_{3,6}$, $A_{4,3}$, and $A_{5,5}$.

Zero external dependencies (no Mathlib), zero `sorry`, zero `grind`, zero custom
axioms, compiled under `-DwarningAsError=true`.
-/

namespace ShiftedSemigroupCore

/-! ## Section 1: Universal Homogenized Monoid & Rao-Socle Duality Involution -/

/-- Membership in the 2D homogenized affine semigroup
    $\widehat{S}(A) = \langle (1, 0), (1, a) : a \in A \rangle \subseteq \mathbb{N}^2$,
    parameterized by a predicate `A : Nat → Prop` bounded by span `c`. -/
inductive HomogMem (A : Nat → Prop) (c : Nat) : Nat → Nat → Prop where
  | zero : HomogMem A c 0 0
  | step0 {p x : Nat} : HomogMem A c p x → HomogMem A c (p + 1) x
  | stepA {p x a : Nat} : A a → a ≤ c → HomogMem A c p x → HomogMem A c (p + 1) (x + a)

/-- Dual shift predicate $\widetilde{A} = \{c - a : a \in A \cup \{0\}\} \setminus \{0\}$. -/
def dualPred (A : Nat → Prop) (c : Nat) (a : Nat) : Prop :=
  a = c ∨ (1 ≤ a ∧ a < c ∧ A (c - a))

/-- Validity of a shift predicate with top span `c`. -/
structure ValidShift (A : Nat → Prop) (c : Nat) : Prop where
  hc_pos : 1 ≤ c
  hc_mem : A c
  hbound : ∀ a, A a → 1 ≤ a ∧ a ≤ c

/-- A 2D Rao-socle peak of $\widehat{S}(A)$ at degree $p$:
    $(p, x) \notin \widehat{S}(A)$ while $(p + 1, x) \in \widehat{S}(A)$ and
    $(p + 1, x + a) \in \widehat{S}(A)$ for every $a \in A$. -/
def IsPeak2D (A : Nat → Prop) (c p x : Nat) : Prop :=
  ¬ HomogMem A c p x ∧
  HomogMem A c (p + 1) x ∧
  (∀ a, A a → HomogMem A c (p + 1) (x + a))

/-! ## Section 2: Universal Zero-Sum Prefix Reduction in Z/cZ (Theorem 2.1(a)) -/

/-- Sum of elements of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-! ## Section 3: Exact Four-Generator Peak-Residue Ceiling (Theorem 3.1(b)) -/

/-- Exact 4-generator homogenized monoid $\widehat{S}(1, b, c)$ represented by
    explicit generator multiplicities `(k0, k1, kb, kc) ∈ ℕ⁴`. -/
def InFourGen (b c p x : Nat) : Prop :=
  ∃ k0 k1 kb kc : Nat, k0 + k1 + kb + kc = p ∧ k1 + kb * b + kc * c = x

/-! ## Section 4: Base-d Hypercube Monomial Curve Family A_{m,d} (Theorem 4.1) -/

/-- Span of the $m$-dimensional base-$d$ hypercube shift set:
    $c(m, d) = \sum_{j=0}^{m-1} d^j = (d^m - 1)/(d - 1)$. -/
def geomSpan (d : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => geomSpan d m + d ^ m

/-- Membership in $p \cdot (A_{m, d} \cup \{0\})$: `x` equals $\sum_{j=0}^{m-1} c_j d^j$
    for some digit vector with `0 ≤ c_j ≤ p`. -/
def InHypercubeSum (m d p x : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ j, j < m → c j ≤ p) ∧
    (List.range m).foldl (fun acc j => acc + c j * d ^ j) 0 = x

/-! ## Section 5: Universal Wilf Positivity Inequality (Theorem 5.1(c)) -/

/-! ## Section 6: Certified Kernel Witnesses -/

/-- Exact peak count formula for $A_{m, d}$: $(d - 2) c + 1 - (d - 1)^m$. -/
def hypercubePeakCount (m d : Nat) : Nat :=
  (d - 2) * geomSpan d m + 1 - (d - 1) ^ m

/-- Exact saturated type formula at $n \equiv 1 \pmod c$: $d^m - (d - 1)^m$. -/
def hypercubeTypeR1 (m d : Nat) : Nat :=
  d ^ m - (d - 1) ^ m

end ShiftedSemigroupCore


