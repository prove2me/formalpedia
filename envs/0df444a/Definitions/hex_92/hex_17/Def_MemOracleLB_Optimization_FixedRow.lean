-- Prove2me | Definitions.hex_92.hex_17.Def_MemOracleLB_Optimization_FixedRow
-- name    : MemOracleLB_Optimization_FixedRow
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:44:16.076817+00:00
-- url     : https://prove2.me/theorems/9217cf5c-d333-4d92-95d3-c36a742d9557
-- title:
--   Fixed public row: hard bodies, first separating query, good event
-- statement:
--   Auxiliary objects for the fixed-public-row version of the hard instance of Section 4 (Vempala, *A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model*).
--
--   Let $m\ge 1$ and $n=m+1$. Write $e_n\in\mathbb R^{n}$ for the last standard basis vector (`eLast m`). For hidden rows $A=(A_1,\dots,A_m)\in(\mathbb R^{n})^m$ the row family `fixedRows A` is $(A_1,\dots,A_m,e_n)$, so the public last row of the hard body is $e_n$ and the objective is $c=e_n$.
--
--   1. **Scaled hard body.** For $L>0$ and $b>0$,
--   $$
--   2K_b(A)=\Bigl\{2x:\ |\langle A_i,x\rangle|\le 1\ (1\le i\le m),\ |x_n|\le bL\Bigr\}.
--   $$
--
--   2. **First separating query.** For a deterministic adaptive strategy `act` (a map from answer histories to a query or an output), `firstSep act A L` is the one-based index $k+1$ of the first query $q$ of the run of `act` against the membership oracle of $2K_1(A)$ with $q\in 2K_3(A)\setminus 2K_1(A)$, and $\infty$ if there is none.
--
--   3. **Good event.** For $C_0>0$, `goodSet C₀ m` is the set of $A$ such that $\|A_i\|\le 2$ for all $i$, and there is a vector $s$ with $\langle A_i,s\rangle=0$ for all $i$, $s_n=1$,
--   $$
--   \frac{\sqrt n}{C_0}\le \|s\|\le C_0\sqrt n,
--   $$
--   and every $y$ with $|\langle A_i,y\rangle|\le 1$ for all $i$ satisfies $\|y-y_n s\|\le C_0\,n^{3/2}$.
--
--   The good event plays the role of the event $H$ of Lemma 4.1 (with $s=R^{-1}e_n$ the long vector); the last condition replaces the bound $\|R^{-1}\|\le C_0 n$.
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, Section 4 (pp.18-20), Lemma 4.1 event H, Definition 4.2

import Mathlib
import Definitions.hex_26.hex_a8.Def_MemOracleLB_Optimization_OracleModel
import Definitions.hex_a2.hex_22.Def_MemOracleLB_Optimization_Partitions

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace MemOracleLB.Optimization

/-- The last standard basis vector of `E (m+1)`; it serves as the public (last) row. -/
def eLast (m : ℕ) : E (m + 1) := WithLp.toLp 2 (Pi.single (Fin.last m) 1)

/-- The hidden rows `A` followed by the fixed public row `eLast m`. -/
def fixedRows {m : ℕ} (A : Fin m → E (m + 1)) : Fin (m + 1) → E (m + 1) :=
  Fin.snoc A (eLast m)

/-- The scaled hard body `2 K_b(A)` with public last row `eLast m`. -/
def scaledHardBody {m : ℕ} (A : Fin m → E (m + 1)) (L b : ℝ) : Set (E (m + 1)) :=
  (fun x => (2 : ℝ) • x) '' hardBody (fixedRows A) L b

/-- One-based index of the first separating query (a point of `2K_3 \ 2K_1`) issued by a
deterministic adaptive strategy run against the membership oracle of `2K_1(A)`;
`⊤` if there is none. -/
def firstSep {m : ℕ} (act : List Bool → Sum (E (m + 1)) ℝ) (A : Fin m → E (m + 1)) (L : ℝ) :
    ℕ∞ :=
  sInf {t | ∃ (k : ℕ) (q : E (m + 1)), t = ((k + 1 : ℕ) : ℕ∞) ∧
    queryAt act (membershipOracle (scaledHardBody A L 1)) k = some q ∧
    q ∈ scaledHardBody A L 3 ∧ q ∉ scaledHardBody A L 1}

/-- Good event for the hidden rows: short rows, a long vector `s` normal to the hidden rows with
`⟪eLast, s⟫ = 1` and length of order `√(m+1)`, and the error bound replacing `‖R⁻¹‖ ≤ C₀ (m+1)`. -/
def goodSet (C₀ : ℝ) (m : ℕ) : Set (Fin m → E (m + 1)) :=
  {A | (∀ i, ‖A i‖ ≤ 2) ∧ ∃ s : E (m + 1), (∀ i, ⟪A i, s⟫ = 0) ∧ ⟪eLast m, s⟫ = 1 ∧
    Real.sqrt (m + 1) / C₀ ≤ ‖s‖ ∧ ‖s‖ ≤ C₀ * Real.sqrt (m + 1) ∧
    ∀ y : E (m + 1), (∀ i, |⟪A i, y⟫| ≤ 1) →
      ‖y - ⟪eLast m, y⟫ • s‖ ≤ C₀ * (m + 1 : ℝ) ^ (3 / 2 : ℝ)}

end MemOracleLB.Optimization


