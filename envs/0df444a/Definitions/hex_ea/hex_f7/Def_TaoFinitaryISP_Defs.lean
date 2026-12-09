-- Prove2me | Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs
-- name    : TaoFinitaryISP_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:02:38.466458+00:00
-- url     : https://prove2.me/theorems/eaf733d9-3faa-5c93-9ba0-7cf000217caf
-- title:
--   Tao (2010): growth functions, tightness, barriers, ISP0 to ISP2, FISP0 to FISP2
-- statement:
--   Definitions from Tao's post: ISP0, ISP1 (Conjectures 1, 2); growth functions, $F$-tight matrices, $F,N_1,N_2,\dots$-tight vectors, ISP2 (Conjecture 5); barriers (Definition 6); FISP0 (Conjecture 7); 1-band-limited operators, FISP1, FISP2 (Conjectures 8, 9). Conventions are listed in the mission description.
-- source:
--   https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjectures 1, 2, 5, 7, 8, 9 and Definition 6

import Mathlib

/-!
# Tao (2010), "Finitary consequences of the invariant subspace problem": definitions and statements

Source: https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/

Conventions (each is recorded in the mission description):
* Tao indexes `ℓ²` from `1`; here the Lean index `k` stands for Tao's index `k + 1`. So Tao's
  `j ≥ M` is `M ≤ j + 1`, Tao's `1 ≤ i ≤ N` is `i < N`, and Tao's `ℓ²(N) = ℂ^N` on `{1, …, N}` is
  `EuclideanSpace ℂ (Fin N)`.
* A growth function is strictly increasing. (With a merely monotone `F`, the constant `F = 0` makes
  FISP0 false for a reason unrelated to ISP: `ℓ²(F(N_*)) = ℓ²(0)` has no unit vectors.)
* Tail sums and the bounds `1/F(·)`, `1/N` are taken in `[0, ∞]`, so `1/F(0)` is `∞` (no constraint)
  when `F(0) = 0`, which is the bound Tao writes for `N_0 = 0`.
* ISP0 asks for a closed invariant subspace other than `{0}` and `H`. (Tao writes "proper", which
  `{0}` satisfies trivially; his proof of ISP1 ⇒ ISP0 shows the intended meaning.)
-/

namespace TaoFinitaryISP

open scoped InnerProductSpace ENNReal NNReal

/-! ### Section 1: ISP0 and ISP1 -/

section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- ISP0 for one operator: a closed `T`-invariant subspace other than `{0}` and `H`. -/
def HasNontrivialClosedInvariant (T : H →L[ℂ] H) : Prop :=
  ∃ V : Submodule ℂ H, IsClosed (V : Set H) ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ ∀ x ∈ V, T x ∈ V

/-- ISP1 for one operator: unit vectors `v, w` with `⟪Tⁿ v, w⟫ = 0` for all `n : ℕ` (`n = 0` included). -/
def HasOrthogonalOrbitPair (T : H →L[ℂ] H) : Prop :=
  ∃ v w : H, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ∀ n : ℕ, ⟪(T ^ n) v, w⟫_ℂ = 0

end Hilbert

/-- Conjecture 1 (ISP0): every bounded operator on an infinite-dimensional complex Hilbert space has a
closed invariant subspace other than `{0}` and the whole space. -/
def ISP0 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, HasNontrivialClosedInvariant T

/-- Conjecture 2 (ISP1): every bounded operator on an infinite-dimensional complex Hilbert space has unit
vectors `v, w` with `⟪Tⁿ v, w⟫ = 0` for all `n`. -/
def ISP1 : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, HasOrthogonalOrbitPair T

/-! ### Growth functions, tightness -/

/-- `ℓ²(ℕ)`; Lean index `k` is Tao's index `k + 1`. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- `ℓ²(N) = ℂ^N`. -/
abbrev Fin2 (N : ℕ) : Type := EuclideanSpace ℂ (Fin N)

/-- A growth function: a strictly increasing `F : ℕ → ℕ`. -/
def IsGrowthFunction (F : ℕ → ℕ) : Prop := StrictMono F

/-- The matrix coefficients of an operator on `ℓ²(ℕ)`: `coeff T i j` is Tao's `a_{i+1, j+1}`,
the `(i+1)`-th coordinate of `T e_{j+1}`. -/
noncomputable def coeff (T : L2 →L[ℂ] L2) (i j : ℕ) : ℂ :=
  ⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ

/-- The matrix coefficients of an operator on `ℓ²(n)`, extended by zero to `ℕ × ℕ`
(`finCoeff T i j` is Tao's `a_{i+1, j+1}`). -/
noncomputable def finCoeff {n : ℕ} (T : Fin2 n →L[ℂ] Fin2 n) (i j : ℕ) : ℂ :=
  if h : i < n ∧ j < n then
    ⟪EuclideanSpace.single (⟨i, h.1⟩ : Fin n) (1 : ℂ), T (EuclideanSpace.single ⟨j, h.2⟩ (1 : ℂ))⟫_ℂ
  else 0

/-- Tao's bounds (1) and (2): for every `N ≥ 1`, each of the rows and each of the columns `1, …, N`
has `ℓ²` mass at most `1/N` at indices `≥ F(N)`. -/
def IsFTight (F : ℕ → ℕ) (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∀ i < N, (∑' j, if F N ≤ j + 1 then (‖a i j‖₊ : ℝ≥0∞) ^ 2 else 0) ≤ (N : ℝ≥0∞)⁻¹) ∧
    (∀ j < N, (∑' i, if F N ≤ i + 1 then (‖a i j‖₊ : ℝ≥0∞) ^ 2 else 0) ≤ (N : ℝ≥0∞)⁻¹)

/-- The tail `∑_{i ≥ M} |x_i|²` in Tao's indexing. -/
noncomputable def tailSq (x : ℕ → ℂ) (M : ℕ) : ℝ≥0∞ :=
  ∑' i, if M ≤ i + 1 then (‖x i‖₊ : ℝ≥0∞) ^ 2 else 0

/-- A vector of `ℓ²(n)` as a sequence, extended by zero. -/
def finSeq {n : ℕ} (v : Fin2 n) (i : ℕ) : ℂ := if h : i < n then v ⟨i, h⟩ else 0

/-- An infinite sequence `0 < N_1 < N_2 < ⋯` (`N k` is Tao's `N_{k+1}`). -/
def IsIncSeq (N : ℕ → ℕ) : Prop := StrictMono N ∧ 0 < N 0

/-- A finite tuple `0 < N_1 < ⋯ < N_m` with `m ≥ 1`, as a list. -/
def IsIncTuple (l : List ℕ) : Prop := l ≠ [] ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, 0 < x

/-- Tao's (3) for an infinite sequence: `∑_{i ≥ N_k} |x_i|² ≤ 1/F(N_{k-1})` for all `k ≥ 1`, `N_0 = 0`.
With `N k = N_{k+1}`, the bound for `N k` uses `F(N_k)`, i.e. `F 0` when `k = 0` and `F (N (k-1))` after. -/
def IsSeqTight (F : ℕ → ℕ) (N : ℕ → ℕ) (x : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, tailSq x (N k) ≤ ((F (if k = 0 then 0 else N (k - 1)) : ℝ≥0∞))⁻¹

/-- Tao's (3) for a finite tuple `l = (N_1, …, N_K)`: `∑_{i ≥ N_k} |x_i|² ≤ 1/F(N_{k-1})` for
`1 ≤ k ≤ K`, `N_0 = 0`. -/
def IsTupleTight (F : ℕ → ℕ) (l : List ℕ) (x : ℕ → ℂ) : Prop :=
  ∀ k (hk : k < l.length), tailSq x l[k] ≤ ((F ((0 :: l)[k]'(by simp; omega)) : ℝ≥0∞))⁻¹

/-- Conjecture 5 (ISP2). -/
def ISP2 : Prop :=
  ∀ F : ℕ → ℕ, IsGrowthFunction F → ∀ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 → IsFTight F (coeff T) →
    ∃ N : ℕ → ℕ, IsIncSeq N ∧ ∃ v w : L2, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      IsSeqTight F N (fun i => v i) ∧ IsSeqTight F N (fun i => w i) ∧
      ∀ n : ℕ, ⟪(T ^ n) v, w⟫_ℂ = 0

/-! ### Section 2: barriers and FISP0 -/

/-- Definition 6: a barrier is a family of tuples `0 < N_1 < ⋯ < N_m` (`m ≥ 1`) such that (i) every
infinite sequence `0 < N_1 < N_2 < ⋯` has an initial segment in the family, and (ii) no member has a
proper initial segment in the family. -/
def IsBarrier (𝒯 : Set (List ℕ)) : Prop :=
  (∀ l ∈ 𝒯, IsIncTuple l) ∧
  (∀ N : ℕ → ℕ, IsIncSeq N → ∃ m : ℕ, (List.ofFn fun i : Fin m => N i) ∈ 𝒯) ∧
  (∀ l ∈ 𝒯, ∀ m' < l.length, l.take m' ∉ 𝒯)

/-- Conjecture 7 (FISP0), with `N_m = l.getLast`. -/
def FISP0 : Prop :=
  ∀ F : ℕ → ℕ, IsGrowthFunction F → ∀ 𝒯 : Set (List ℕ), IsBarrier 𝒯 →
    ∃ Nstar : ℕ, ∀ T : Fin2 (F Nstar) →L[ℂ] Fin2 (F Nstar), ‖T‖ ≤ 1 → IsFTight F (finCoeff T) →
      ∃ l ∈ 𝒯, (∀ x ∈ l, x < Nstar) ∧ ∃ v w : Fin2 (F Nstar), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
        IsTupleTight F l (finSeq v) ∧ IsTupleTight F l (finSeq w) ∧
        ∀ n ≤ F (l.getLast?.getD 0),
          ‖⟪(T ^ n) v, w⟫_ℂ‖ ≤ 1 / (F (l.getLast?.getD 0) : ℝ)

/-! ### Section 3: special cases -/

/-- 1-band-limited: `a_{ij} = 0` unless `|i - j| ≤ 1`. -/
def IsOneBandLimited (a : ℕ → ℕ → ℂ) : Prop := ∀ i j : ℕ, 1 < Int.natAbs ((i : ℤ) - j) → a i j = 0

/-- Conjecture 8 (FISP1). -/
def FISP1 : Prop :=
  ∀ F : ℕ → ℕ, IsGrowthFunction F → ∀ ε : ℝ, 0 < ε →
    ∃ Nstar : ℕ, ∀ T : Fin2 (F Nstar) →L[ℂ] Fin2 (F Nstar), ‖T‖ ≤ 1 → IsOneBandLimited (finCoeff T) →
      ∃ N : ℕ, 0 < N ∧ N < Nstar ∧ ∃ v w : Fin2 (F Nstar), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
        tailSq (finSeq v) N ≤ ENNReal.ofReal (ε ^ 2) ∧ tailSq (finSeq w) N ≤ ENNReal.ofReal (ε ^ 2) ∧
        ∀ n ≤ F N, ‖⟪(T ^ n) v, w⟫_ℂ‖ ≤ 1 / (F N : ℝ)

/-- Conjecture 9 (FISP2). -/
def FISP2 : Prop :=
  ∀ F : ℕ → ℕ, IsGrowthFunction F → ∀ ε : ℝ, 0 < ε →
    ∀ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 → IsOneBandLimited (coeff T) →
      ∃ N : ℕ, 0 < N ∧ ∃ v w : L2, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
        tailSq (fun i => v i) N ≤ ENNReal.ofReal (ε ^ 2) ∧
        tailSq (fun i => w i) N ≤ ENNReal.ofReal (ε ^ 2) ∧
        ∀ n ≤ F N, ‖⟪(T ^ n) v, w⟫_ℂ‖ ≤ 1 / (F N : ℝ)

end TaoFinitaryISP


