-- Prove2me | Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
-- name    : FeldmanNissan2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:26:33.538776+00:00
-- url     : https://prove2.me/theorems/b1bdca85-e265-5039-9743-123a3b412df0
-- title:
--   Additive values, 2- and k-maximin shares, PMMS, EFX, EPMMS, feasible bundles, identical rankings, leximin, constants and instances
-- statement:
--   Goods are `Fin m`, agents `Fin n`, allocations `X : Fin m → Fin n`. $v(S)=\sum_{g\in S}v(g)$; $\mu_v(2,S)=\max_{A\subseteq S}\min(v(A),v(S\setminus A))$; $\mu_v(k,S)$ the $k$-maximin share. $\alpha$-PMMS: $v_i(X_i)\ge\alpha\mu_i(2,X_i\cup X_j)$ for $i\ne j$; $\alpha$-EFX: $v_i(X_i)\ge\alpha v_i(X_j\setminus\{g\})$; $\alpha$-EPMMS: each agent has a certificate allocation agreeing on her bundle against which she is $\alpha$-PMMS; an $\alpha$-feasible bundle admits a partition of the other goods into $n-1$ parts against each of which it is $\alpha$-PMMS. Identical rankings: one order of goods that every agent weakly prefers. Leximin: lexicographically maximal sorted value vector. Constants $\gamma=2(\sqrt2-1)$, $\alpha^*=(16-2\sqrt{19})/9$, $\beta'=(2\sqrt{19}-4)/5$, $t=(\sqrt{79}-5)/4$ and the instances of Theorems 3.2, 5.1, 5.2 and Appendix A.
-- source:
--   M. Feldman and Y. Nissan, Pairwise Maximin Share and Its Epistemic Relaxation: Improved Approximations and Impossibilities, arXiv:2612.06515v1 (2026), Section 2, Theorems 3.2, 4.1, 5.1, 5.2 and Appendix A

import Mathlib

/-!
# Definitions for Feldman and Nissan (2026), *Pairwise Maximin Share and Its Epistemic
# Relaxation: Improved Approximations and Impossibilities*

Source: Michal Feldman and Yael Nissan, arXiv:2612.06515v1 (2026), Section 2 (Definitions 2.1 to
2.7), Section 5 (Theorems 5.1 and 5.2) and Appendix A.

Goods are `Fin m`, agents are `Fin n`. A valuation of one agent is `v : Fin m → ℝ` (nonnegativity
is a hypothesis where the paper assumes it), extended additively to bundles by `val`. An
allocation is a map `X : Fin m → Fin n` sending every good to the agent who receives it; agent
`i`'s bundle is `bundle X i`. A labelled partition of a set `S` into `k` (possibly empty) parts is
a map `Y : Fin m → Fin k`, whose `j`-th part is `S.filter (Y · = j)` (values outside `S` are
ignored). `mu2 v S` is the 2-maximin share `μ_v(2, S) = max_{A ⊆ S} min (v A, v (S \ A))`, and
`muK v k S` is the `k`-maximin share `μ_v(k, S)` (meaningful for `k ≥ 1`).
-/

namespace FeldmanNissan2026

variable {m n : ℕ}

/-- Additive value of a bundle: `v(S) = ∑_{g ∈ S} v(g)`. -/
def val (v : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∑ g ∈ S, v g

/-- The 2-maximin share `μ_v(2, S) = max over partitions (A, S \ A) of min (v A, v (S \ A))`. -/
noncomputable def mu2 (v : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  S.powerset.sup' (Finset.powerset_nonempty S) fun A => min (val v A) (val v (S \ A))

/-- The `j`-th part of the labelled partition `Y` of `S`. -/
def part {k : ℕ} (S : Finset (Fin m)) (Y : Fin m → Fin k) (j : Fin k) : Finset (Fin m) :=
  S.filter fun g => Y g = j

/-- The `k`-maximin share `μ_v(k, S)` (Definition 2.1), for `k ≥ 1`. -/
noncomputable def muK (v : Fin m → ℝ) (k : ℕ) (S : Finset (Fin m)) : ℝ :=
  ⨆ Y : Fin m → Fin k, ⨅ j : Fin k, val v (part S Y j)

/-- Agent `i`'s bundle under the allocation `X`. -/
def bundle (X : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun g => X g = i

/-- All valuations are nonnegative. -/
def Nonneg (v : Fin n → Fin m → ℝ) : Prop := ∀ i g, 0 ≤ v i g

/-- `α`-PMMS (Definition 2.3): `v_i(X_i) ≥ α μ_i(2, X_i ∪ X_j)` for all agents `i ≠ j`. -/
def IsPMMS (v : Fin n → Fin m → ℝ) (α : ℝ) (X : Fin m → Fin n) : Prop :=
  ∀ i j, i ≠ j → α * mu2 (v i) (bundle X i ∪ bundle X j) ≤ val (v i) (bundle X i)

/-- `α`-EFX (Definition 2.2): `v_i(X_i) ≥ α v_i(X_j \ {g})` for all agents `i ≠ j` and every
`g ∈ X_j`. -/
def IsEFX (v : Fin n → Fin m → ℝ) (α : ℝ) (X : Fin m → Fin n) : Prop :=
  ∀ i j, i ≠ j → ∀ g ∈ bundle X j, α * val (v i) ((bundle X j).erase g) ≤ val (v i) (bundle X i)

/-- `α`-EPMMS (Definition 2.4): every agent `i` has a certificate allocation `Y` with
`Y_i = X_i` and `v_i(X_i) ≥ α μ_i(2, X_i ∪ Y_j)` for every agent `j`. -/
def IsEPMMS (v : Fin n → Fin m → ℝ) (α : ℝ) (X : Fin m → Fin n) : Prop :=
  ∀ i, ∃ Y : Fin m → Fin n, (∀ g, Y g = i ↔ X g = i) ∧
    ∀ j, α * mu2 (v i) (bundle X i ∪ bundle Y j) ≤ val (v i) (bundle X i)

/-- `α`-feasible bundle (Definition 2.5) for a valuation `v` with `n ≥ 1` agents: the goods
outside `A` admit a partition into `n - 1` labelled parts (the goods sent to `none` are exactly
those of `A`) with `v(A) ≥ α μ_v(2, A ∪ Y_j)` for every part. For `n = 1` only `A = univ` is
feasible. -/
def IsFeasible (v : Fin m → ℝ) (n : ℕ) (α : ℝ) (A : Finset (Fin m)) : Prop :=
  ∃ Y : Fin m → Option (Fin (n - 1)), (∀ g, Y g = none ↔ g ∈ A) ∧
    ∀ j : Fin (n - 1), α * mu2 v (A ∪ Finset.univ.filter fun g => Y g = some j) ≤ val v A

/-- Identical rankings (Definition 2.7): one ordering `σ` of the goods with
`v_i(σ 0) ≥ v_i(σ 1) ≥ ⋯` for every agent. -/
def IdenticalRankings (v : Fin n → Fin m → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i, Antitone fun k => v i (σ k)

/-- A common strict ranking: one ordering `σ` with `v_i(σ 0) > v_i(σ 1) > ⋯` for every agent. -/
def CommonStrictRanking (v : Fin n → Fin m → ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), ∀ i, StrictAnti fun k => v i (σ k)

/-- The values of the parts of a labelled `k`-partition of `S`, sorted nondecreasingly. -/
noncomputable def sortedVals (v : Fin m → ℝ) (S : Finset (Fin m)) (k : ℕ)
    (Y : Fin m → Fin k) : List ℝ :=
  (List.ofFn fun j => val v (part S Y j)).mergeSort fun a b => decide (a ≤ b)

/-- A leximin `k`-partition of `S`: no labelled `k`-partition of `S` has a lexicographically
larger nondecreasingly sorted value vector. -/
def IsLeximin (v : Fin m → ℝ) (S : Finset (Fin m)) (k : ℕ) (Y : Fin m → Fin k) : Prop :=
  ∀ Y' : Fin m → Fin k, ¬ List.Lex (· < ·) (sortedVals v S k Y) (sortedVals v S k Y')

/-- `γ = 2(√2 - 1)`, equation (1). -/
noncomputable def γ : ℝ := 2 * (Real.sqrt 2 - 1)

/-- `α* = (16 - 2√19)/9` of Theorem 4.1. -/
noncomputable def αStar : ℝ := (16 - 2 * Real.sqrt 19) / 9

/-- `β' = (2√19 - 4)/5` of Theorem 4.1. -/
noncomputable def βPrime : ℝ := (2 * Real.sqrt 19 - 4) / 5

/-- `t = (√79 - 5)/4` of Theorem 5.2. -/
noncomputable def tTwo : ℝ := (Real.sqrt 79 - 5) / 4

/-- The valuation of Theorem 3.2 on goods `u₁, u₂, u₃, a, b, c` (indices `0, …, 5`):
`1, 1, 1, (√2 - 1)/2, 1/2, √2/2`. -/
noncomputable def vTight : Fin 6 → ℝ :=
  ![1, 1, 1, (Real.sqrt 2 - 1) / 2, 1 / 2, Real.sqrt 2 / 2]

/-- The instance of Theorem 5.2: goods `0..4` are the copies of `A`, `5..9` of `B`, `10..24` of
`C`; agents `0, 1, 2` value `A, B, C` at `4t - 3, 16(1 - t), 1` and agents `3, 4, 5` at
`16(1 - t), 4t - 3, 1`. -/
noncomputable def vTwoTypes (i : Fin 6) (g : Fin 25) : ℝ :=
  if g.val < 5 then (if i.val < 3 then 4 * tTwo - 3 else 16 * (1 - tTwo))
  else if g.val < 10 then (if i.val < 3 then 16 * (1 - tTwo) else 4 * tTwo - 3)
  else 1

/-- The instance of Theorem 5.1 (three agents, 15 goods listed in the common order
`x₁, y₁, z₁, x₂, y₂, z₂, x₃, y₃, z₃, a₁, a₂, c, b₁, b₂, d`). -/
def vIdentical : Fin 3 → Fin 15 → ℝ :=
  ![![48548, 48001, 48000, 12084, 12001, 12000, 3116, 3001, 3000, 572, 532, 152, 88, 80, 8],
    ![48532, 48001, 48000, 12004, 12001, 12000, 3004, 3001, 3000, 636, 560, 140, 60, 32, 8],
    ![48536, 48001, 48000, 12080, 12001, 12000, 3112, 3001, 3000, 540, 532, 160, 52, 44, 8]]

/-- The valuation of Appendix A (from Feldman, Fiat, Nissan and Ponitka, Lemma A.6):
goods worth `1, 4, 4, 6, 6, 6`. -/
def vAppA : Fin 6 → ℝ := ![1, 4, 4, 6, 6, 6]

end FeldmanNissan2026


