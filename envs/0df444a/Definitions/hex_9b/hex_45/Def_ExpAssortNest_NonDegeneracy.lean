-- Prove2me | Definitions.hex_9b.hex_45.Def_ExpAssortNest_NonDegeneracy
-- name    : ExpAssortNest_NonDegeneracy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:03:10.203335+00:00
-- url     : https://prove2.me/theorems/9b453748-bdc9-5373-8558-3f7a3cb648ea
-- title:
--   Assumption 12 — non-degeneracy in general position (and the weakened form used for Lemma 19)
-- statement:
--   For nests $N\neq N'$ and experimental assortments $S,S'$ with (i) $N\cap S,N\cap S',N'\cap S,N'\cap S'\neq\emptyset$, (ii) $N\cap S\subsetneq N$ or $N\cap S'\subsetneq N$, and $N'\cap S\subsetneq N'$ or $N'\cap S'\subsetneq N'$, (iii) $(N\cap S,N'\cap S)\neq(N\cap S',N'\cap S')$:
--   $$\det\begin{pmatrix}\log\frac{v(N\cap S)}{v(N)}&\log\frac{v(N'\cap S)}{v(N')}\\ \log\frac{v(N\cap S')}{v(N)}&\log\frac{v(N'\cap S')}{v(N')}\end{pmatrix}\neq0,\qquad v(A)=\sum_{i\in A}v_i.$$
--   `NonDegeneratePair` is this for one pair, `NonDegenerate` for all pairs of nests of a model. `NonDegeneratePairW` adds (iv): neither $(N\cap S,N'\cap S)$ nor $(N\cap S',N'\cap S')$ equals $(N,N')$.
--
--   **Formalization Note** As printed, the assumption fails whenever some $S$ in the family contains $N\cup N'$ and some $S'$ meets both nests partially (the first row is $(0,0)$), e.g. $n=8$, $b=2$, $N=\{000,001\}$, $N'=\{010,011\}$, $S=S_{1,-1}$, $S'=S_{3,-0}$; (iv) excludes exactly those pairs, so the printed form implies the weakened one.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Assumption 12, pp. 37–38

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit

namespace ExpAssortNest

/-!
# Assumption 12 (Non-degeneracy in General Position)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Assumption 12, pp. 37–38.

Fix two distinct nests `N, N'`. For any two experimental assortments `S, S' ∈ S` with
(i) `N ∩ S, N ∩ S', N' ∩ S, N' ∩ S' ≠ ∅`,
(ii) `N ∩ S ⊊ N or N ∩ S' ⊊ N`, and `N' ∩ S ⊊ N' or N' ∩ S' ⊊ N'`,
(iii) `(N ∩ S, N' ∩ S) ≠ (N ∩ S', N' ∩ S')`,
the matrix `[[log(v(N∩S)/v(N)), log(v(N'∩S)/v(N'))], [log(v(N∩S')/v(N)), log(v(N'∩S')/v(N'))]]`
is nonsingular, where `v(A) := ∑_{i ∈ A} v_i`.

**Formalization Note.**
* `A12Conditions N N' S S'` is (i)–(iii); `logFracDet v N N' S S'` is the determinant.
* `NonDegeneratePair v F N N'` is the printed condition for one pair of item sets and a
  family `F`; `NonDegenerate M F` is Assumption 12 for a two-level model (all pairs of
  distinct nests).
* `NonDegeneratePairW` is the weakened condition used for Lemma 19: it additionally requires
  (iv) `(N ∩ S, N' ∩ S) ≠ (N, N')` and `(N ∩ S', N' ∩ S') ≠ (N, N')`. The printed assumption
  fails whenever some `S ∈ F` contains `N ∪ N'` and some `S' ∈ F` meets both nests partially
  (the first row is `(0, 0)`); (iv) excludes exactly those pairs, so the printed condition
  implies the weakened one.
-/

/-- `v(A) = ∑_{i ∈ A} v_i`. -/
def wsum {n : ℕ} (v : Fin n → ℝ) (A : Finset (Fin n)) : ℝ := ∑ i ∈ A, v i

/-- Requirements (i)–(iii) of Assumption 12 on the assortments `S, S'` and nests `N, N'`. -/
def A12Conditions {n : ℕ} (N N' S S' : Finset (Fin n)) : Prop :=
  (N ∩ S).Nonempty ∧ (N ∩ S').Nonempty ∧ (N' ∩ S).Nonempty ∧ (N' ∩ S').Nonempty ∧
    (N ∩ S ⊂ N ∨ N ∩ S' ⊂ N) ∧ (N' ∩ S ⊂ N' ∨ N' ∩ S' ⊂ N') ∧
    (N ∩ S, N' ∩ S) ≠ (N ∩ S', N' ∩ S')

/-- The determinant of the matrix of log intersection fractions in Assumption 12. -/
noncomputable def logFracDet {n : ℕ} (v : Fin n → ℝ) (N N' S S' : Finset (Fin n)) : ℝ :=
  Real.log (wsum v (N ∩ S) / wsum v N) * Real.log (wsum v (N' ∩ S') / wsum v N') -
    Real.log (wsum v (N' ∩ S) / wsum v N') * Real.log (wsum v (N ∩ S') / wsum v N)

/-- Assumption 12 as printed, for one pair of item sets `N, N'` and a family `F`. -/
def NonDegeneratePair {n : ℕ} (v : Fin n → ℝ) (F : Finset (Finset (Fin n)))
    (N N' : Finset (Fin n)) : Prop :=
  ∀ S ∈ F, ∀ S' ∈ F, A12Conditions N N' S S' → logFracDet v N N' S S' ≠ 0

/-- Assumption 12 for a two-level Nested Logit model: every pair of distinct nests. -/
def NonDegenerate {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ N ∈ M.P.parts, ∀ N' ∈ M.P.parts, N ≠ N' → NonDegeneratePair M.v F N N'

/-- The weakened Assumption 12 for one pair: (i)–(iii) and (iv) neither induced pair is the
pair of full nests `(N, N')`. Implied by `NonDegeneratePair`. -/
def NonDegeneratePairW {n : ℕ} (v : Fin n → ℝ) (F : Finset (Finset (Fin n)))
    (N N' : Finset (Fin n)) : Prop :=
  ∀ S ∈ F, ∀ S' ∈ F, A12Conditions N N' S S' →
    (N ∩ S, N' ∩ S) ≠ (N, N') → (N ∩ S', N' ∩ S') ≠ (N, N') → logFracDet v N N' S S' ≠ 0

end ExpAssortNest


