-- Prove2me | Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
-- name    : ProperDelayMajorization_9ZSVFM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:10:27.137347+00:00
-- url     : https://prove2.me/theorems/4d2c7c44-cc1e-58f8-ab56-791180a3ff4a
-- title:
--   Core Lean 4 Definitions for Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks** (`ARR-2026-127X6SRKAV9ZSVFM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ProperDelayMajorization.lean` ([AIRR.SCIENCE record `ARR-2026-127X6SRKAV9ZSVFM`](https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean (definitions)

/-
  ProperDelayMajorization.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
  "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws,
   Operator Stability, and Mode-Resolved Obstructions for Passive Networks"
  Author: Lluis Eriksson (AIRR record ARR-2026-127X6SRKAV9ZSVFM, v2)
  License: MIT
-/

namespace ProperDelayMajorization

/-- Exact Gaussian integers Z[i] for zero-float Hermitian block algebra. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def iUnit : GInt := ⟨0, 1⟩

def conj (z : GInt) : GInt := ⟨z.re, -z.im⟩
def add (z w : GInt) : GInt := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GInt) : GInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GInt) : GInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def scale (c : Int) (z : GInt) : GInt := ⟨c * z.re, c * z.im⟩
def normSq (z : GInt) : Int := z.re * z.re + z.im * z.im

end GInt

/-! ### Section 1: Prefix sums, weak majorization, shift invariance, and positivity dominance -/

/-- Sum of the first `r` entries of an integer list (Ky Fan prefix functional). -/
def prefixSum : Nat → List Int → Int
  | 0, _ => 0
  | _, [] => 0
  | r + 1, x :: xs => x + prefixSum r xs

/-- Weak submajorization `x ≺_w y` up to prefix depth `m`: `prefixSum r x ≤ prefixSum r y` for all `r ≤ m`. -/
def WeakMaj (m : Nat) (x y : List Int) : Prop :=
  ∀ r, r ≤ m → prefixSum r x ≤ prefixSum r y

/-- Componentwise list addition (exact Riemann-sum aggregation over time slices). -/
def addList : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x + y) :: addList xs ys

/-- Uniform scalar shift `x ↦ x + c · 1` corresponding to `Q ↦ Q + c I`. -/
def shiftList (c : Int) (xs : List Int) : List Int :=
  xs.map (· + c)

/-- Spectral-spread vector `Spr⁺_j(λ) = λ_j - λ_{N-j+1}` formed from top and reversed bottom lists. -/
def sprPair (top bot : List Int) : List Int :=
  match top, bot with
  | [], _ => []
  | _, [] => []
  | t :: ts, b :: bs => (t - b) :: sprPair ts bs

def AllNonneg (xs : List Int) : Prop :=
  ∀ x, x ∈ xs → 0 ≤ x

/-! ### Section 2: Exact Three-Term Nonnegative Slack Decomposition & Near-Rigidity (Theorem 6.1, Cor 6.2) -/

/-! ### Section 3: Exact 2x2 Hermitian Block Algebra, Diagonal Detuning, and Coupled-Mode Generator -/

/-- Exact 2x2 Hermitian matrix `[[a, conj b], [b, c]]` over `Z[i]`. -/
structure Herm2 where
  a : Int
  c : Int
  b : GInt
  deriving DecidableEq, Repr

namespace Herm2

def trace (Q : Herm2) : Int := Q.a + Q.c
def det (Q : Herm2) : Int := Q.a * Q.c - Q.b.normSq
def spreadSq (Q : Herm2) : Int := (Q.a - Q.c) * (Q.a - Q.c) + 4 * Q.b.normSq
def isPSD (Q : Herm2) : Prop := 0 ≤ Q.a ∧ 0 ≤ Q.c ∧ 0 ≤ Q.det

/-- Reflection identity `Q - J Q J = 2 [[0, conj b], [b, 0]]` with `J = diag(1, -1)`. -/
def reflectionDiff (Q : Herm2) : Herm2 :=
  ⟨Q.a - Q.a, Q.c - Q.c, GInt.sub Q.b (GInt.scale (-1) Q.b)⟩

/-- Exact complex coupled-mode positive generator `Q_d = [[d, i d], [-i d, d]]` (Theorem 4.1 & 5.1).
    Its bottom-left entry is `b = -i d`, so its top-right entry is `conj b = +i d`. -/
def coupledMode (d : Int) : Herm2 :=
  ⟨d, d, ⟨0, -d⟩⟩

end Herm2

/-! ### Section 4: Exact Gap-Free Operator Stability Identity & Positive Frobenius Bound (Theorems 6.3, 6.4) -/

/-! ### Section 5: Counterexamples, Separations, and Multi-Arc McMillan-Degree Obstruction -/

end ProperDelayMajorization


