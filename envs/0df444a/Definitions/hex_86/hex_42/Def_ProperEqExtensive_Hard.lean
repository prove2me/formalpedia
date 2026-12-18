-- Prove2me | Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard
-- name    : ProperEqExtensive_Hard
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:57.545297+00:00
-- url     : https://prove2.me/theorems/86426232-6bdc-5dcc-94c7-580279c71eef
-- title:
--   The Kohlberg–Mertens symbolic response on the hypercube and the decision problems of Theorem 3.3 and Corollary 3.8
-- statement:
--   A KM ordering of $\{0,1\}^d$ for $u$ is an enumeration $s_0,\dots,s_{2^d-1}$ of all vertices with $\langle u,s_i\rangle\ge\langle u,s_j\rangle$ for $i\le j$. The KM best response is the vector of formal polynomials $x[k]=\sum_i\varepsilon^is_i[k]\in\mathbb Z[\varepsilon]$; the power of $\varepsilon$ in its leading term is the lowest exponent with a nonzero coefficient (the dominant term as $\varepsilon\to0$). Theorem 3.2's promise instances encode $u\in\mathbb Q^{d+1}$ for which all KM orderings give the same leading exponent of $x[1]$, and the correct answer is that exponent in binary. Theorem 3.3's YES (NO) instances are codes of valid instances where player 2 plays $0$ ($1$) in every normal-form proper equilibrium. Corollary 3.8's language consists of codes of a valid instance and a rational profile $(x,y)$ that is a normal-form proper equilibrium.
--
--   **Formalization Note** Theorem 3.2 types $x\in[0,1]^d$, which the unnormalised sum is not for a numeric $\varepsilon$; the symbol $\varepsilon$ is formal (as the theorem says), so $x$ is a vector of formal polynomials. Normalizing by $\sum_i\varepsilon^i$ would not change the leading exponent.
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Theorem 3.2, p. 8 (PDF 10); Theorem 3.3, p. 8 (PDF 10); Corollary 3.8, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

noncomputable section

namespace ProperEqExtensive

open Classical

/-! ### The Kohlberg–Mertens symbolic best response on the hypercube (Theorem 3.2) -/

/-- The 0/1 vector of a hypercube vertex `b ∈ {0,1}^d`. -/
def hcVec {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ := fun k => if b k then 1 else 0

/-- A KM ordering: an enumeration `s_0, …, s_{2^d−1}` of all vertices of `{0,1}^d` in descending
order of utility `⟨u, s⟩` (ties broken arbitrarily). -/
def IsKMOrder {d : ℕ} (u : Fin d → ℝ) (e : Fin (2 ^ d) → (Fin d → Bool)) : Prop :=
  Function.Bijective e ∧ ∀ i j : Fin (2 ^ d), i ≤ j → ip u (hcVec (e j)) ≤ ip u (hcVec (e i))

/-- Coordinate `k` of the KM best response `x = ∑_{i=0}^{2^d−1} ε^i s_i`, as a formal polynomial
in the symbol `ε`. -/
def kmPoly {d : ℕ} (e : Fin (2 ^ d) → (Fin d → Bool)) (k : Fin d) : Polynomial ℤ :=
  ∑ i : Fin (2 ^ d), if e i k then Polynomial.X ^ (i : ℕ) else 0

/-- The power of `ε` in the leading term (the dominant term as `ε → 0`, i.e. the lowest power with
nonzero coefficient) of a coordinate of the KM best response. -/
def kmLeadExp {d : ℕ} (e : Fin (2 ^ d) → (Fin d → Bool)) (k : Fin d) : ℕ :=
  (kmPoly e k).natTrailingDegree

/-- Theorem 3.2's promise: the input encodes a rational utility vector `u ∈ ℚ^{d+1}` (so that the
first coordinate `x[1]` exists) and every KM best response has the same leading exponent in its
first coordinate. -/
def kmValid (c : List Bool) : Prop :=
  ∃ (d : ℕ) (u : Fin (d + 1) → ℚ), c = encRatVec u ∧
    ∀ e e', IsKMOrder (ratVec u) e → IsKMOrder (ratVec u) e' → kmLeadExp e 0 = kmLeadExp e' 0

/-- Theorem 3.2's correct answers: the (binary code of the) leading exponent of `x*[1]` for a KM
best response `x*`. -/
def kmCorrect (c y : List Bool) : Prop :=
  ∃ (d : ℕ) (u : Fin (d + 1) → ℚ), c = encRatVec u ∧
    ∃ e, IsKMOrder (ratVec u) e ∧ y = encNat (kmLeadExp e 0)

/-! ### The decision problems of Theorem 3.3 and Corollary 3.8 -/

/-- YES instances of Theorem 3.3: codes of valid instances in which player 2 deterministically
plays `0` in every normal-form proper equilibrium. -/
def thm33Yes : Set (List Bool) := {c | ∃ I : PolyInst, c = I.enc ∧ I.P2AlwaysPlays 0}

/-- NO instances of Theorem 3.3: codes of valid instances in which player 2 deterministically
plays `1` in every normal-form proper equilibrium. -/
def thm33No : Set (List Bool) := {c | ∃ I : PolyInst, c = I.enc ∧ I.P2AlwaysPlays 1}

/-- Corollary 3.8's language: codes of a valid two-player identical-interest polytope game instance
(explicit constraints for player 1, pure set `{0,1}` for player 2) together with a rational profile
`(x, y)` that is a normal-form proper equilibrium. -/
def peCheckLang : CookPvsNP.Lang Bool :=
  {c | ∃ (I : PolyInst) (x : Fin I.n1 → ℚ) (y : ℚ),
      c = I.enc ++ encRatVec x ++ encRat y ∧ I.Valid ∧
      ∃ V0 : Finset (Fin I.n1 → ℝ), (V0 : Set (Fin I.n1 → ℝ)) = Set.extremePoints ℝ I.X ∧
        (I.game V0).IsProperEqPoint (I.profile (ratVec x) (y : ℝ))}

end ProperEqExtensive


