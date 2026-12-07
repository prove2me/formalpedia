-- Prove2me | Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
-- name    : GeneralQPA_Diagrams
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:22.84024+00:00
-- url     : https://prove2.me/theorems/e64f4abc-f79b-5cc9-a644-02efb118b584
-- title:
--   Young diagrams, row gaps, the overhang removal rule, F-symbols and spectra
-- statement:
--   This module fixes the combinatorial data of the paper. A (mixed) Young diagram with $d$ rows is a vector $[\varsigma]=[\varsigma_1,\dots,\varsigma_d]\in\mathbb Z^d$ (Section S1 B: entries may be negative); $[\varsigma]\vdash_d n$ means an ordinary diagram with $n$ boxes. Row gaps are $\Delta_{i,j}=\varsigma_i-\varsigma_j$, shifted gaps $\tilde\Delta_{i,j}=\Delta_{i,j}+(j-i)$, with the convention $\varsigma_{d+1}=-\infty$.
--
--   1. **Valid environments** (p. 22): $[\lambda]=[\varsigma-\mathbf m]$ with $0\le m_i\le\Delta_{i,i+1}$ and $\sum_im_i=m$, i.e. $c^{[m][\lambda]}_{[\varsigma]}=1$ (Pieri rule).
--   2. **Overhang removal rule** (Definition 2): with the terminal row $i^*=\min\{i\mid\Delta_{k,i+1}>m\}$, $\mu_i=\varsigma_i$ ($i<k$), $\varsigma_{i+1}$ ($k\le i<i^*$), $\varsigma_k-m$ ($i=i^*$), $\varsigma_i$ ($i>i^*$).
--   3. **Spectra**: sorted probability vectors $p$, gaps $D_{i,j}=p_i-p_j$, the set $J$ and $D_{k,\min}=\min_{j\in J}D_{j,j+1}$, the constants $c=12$, $N_0$, $N$ of Lemma S5.36, the reindexing $q$ of Eq. (S56), the typical region $R_\epsilon$ of Eq. (S31).
--   4. **F-symbols** (Eq. (S19)) $F[[\lambda][m-1][1];[\varsigma-e_i][m];[\varsigma]]=\sqrt{\frac1m\prod_j(\varsigma_i-\lambda_j+j-i)/\prod_{j\ne i}(\varsigma_i-\varsigma_j+j-i)}$ when $[\varsigma-e_i]$ is valid and $0$ otherwise; the leading coefficients $A_i([\bar\varsigma],R)=\frac1R\prod_j(\bar\Delta_{i,j}+R_j)/\prod_{j\ne i}\bar\Delta_{i,j}$ and the overhang rates $R^{[\mu]}$ (Eqs. (S236)–(S237)).
--   5. **Main terms**: $C_R([\bar\varsigma])$ of Eq. (S177), the one-site coefficient of Eq. (S257), the prefactor $C_n$ of Eq. (S165), rising and falling factorials, and $g(x)=x\ln x$.
--
--   **Formalization Note** Indices are 0-based (`Fin d`); the convention $\Delta_{d,d+1}=\infty$ is encoded by quantifying next-row conditions over existing rows only.
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Definition 1 (p. 2), Definition 2 (p. 4), Eq. (14) (p. 5), Section S1 B (PDF 19–20), p. 6 (PDF 22), Eqs. (S19), (S30)–(S31), (S56), (S165), (S177), (S236)–(S237), Lemma S5.36 (PDF 23–81)

import Mathlib

/-!
# Young diagrams, row gaps, the overhang removal rule, F-symbols and spectra

Li, Theil, Harrow, Chuang, *Quantum Purity Amplification for Arbitrary Eigenstates and Multiple
Outputs*, arXiv:2605.21570v2: Definition 1 (p. 2), Definition 2 (p. 4), Eq. (14) (p. 5),
Section S1 B (PDF 19–20), Eq. (S12)ff. (PDF 22), Eqs. (S19), (S30)–(S31) (PDF 23–24),
Eq. (S56) (PDF 27), Eqs. (S165), (S177) (PDF 45–46), Eqs. (S236)–(S237) (PDF 53),
Lemma S5.36 (PDF 81).

**Indexing.** Rows, symbols and spectral indices are `Fin d`, **0-based**: Lean row `i` is the
paper's row `i + 1`. Differences of indices such as `(j − i)` in the F-symbols are the same in
both conventions. The paper's convention `ς_{d+1} = −∞` (row gaps `∆_{d,d+1} = ∞`) is encoded by
quantifying "next row" conditions over `i.val + 1 < d` only.

**Young diagrams.** A (mixed) Young diagram with `d` rows is a vector `ς : Fin d → ℤ`
(Section S1 B a: entries may be negative); it is a valid diagram when nonincreasing.
`ς ⊢_d n` (an ordinary diagram with `n` boxes and at most `d` rows) is `IsPartitionOf n ς`.
-/

noncomputable section

namespace GeneralQPA

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- A (mixed) Young diagram `[ς] = [ς_1, …, ς_d]`, as its row vector (Section S1 B, Eq. (S1));
entries may be negative. Lean row `i` is the paper's row `i + 1`. -/
abbrev YD (d : ℕ) := Fin d → ℤ

/-- `[ς]` is a valid (mixed) Young diagram: its rows are nonincreasing. -/
def IsYD {d : ℕ} (ς : YD d) : Prop := Antitone ς

/-- `[ς] ⊢_d n`: an ordinary Young diagram with `n` boxes and at most `d` rows
(nonincreasing, nonnegative rows summing to `n`). -/
def IsPartitionOf {d : ℕ} (n : ℕ) (ς : YD d) : Prop :=
  Antitone ς ∧ (∀ i, 0 ≤ ς i) ∧ ∑ i, ς i = (n : ℤ)

/-- The finite set of all `[ς] ⊢_d n`. -/
def partitionsOf (d n : ℕ) : Finset (YD d) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) n).filter (IsPartitionOf n)

/-- Row gap `∆_{i,j} = ς_i − ς_j` (main text, p. 4). -/
def gap {d : ℕ} (ς : YD d) (i j : Fin d) : ℤ := ς i - ς j

/-- Shifted row gap `∆̃_{i,j} = ∆_{i,j} + (j − i)` (notation of Eq. (S118); `w̃_{i,b} = w_{i,b} − i`
of Eq. (S61)). The shift `j − i` is the same for 0-based and 1-based indices. -/
def shiftedGap {d : ℕ} (ς : YD d) (i j : Fin d) : ℤ := ς i - ς j + ((j : ℤ) - (i : ℤ))

/-- The unit vector `e_i`. -/
def unitVec {d : ℕ} (i : Fin d) : YD d := fun j => if j = i then 1 else 0

/-- The row `i + 1` (Lean index) when it exists. -/
def nextRow {d : ℕ} (i : Fin d) (h : i.val + 1 < d) : Fin d := ⟨i.val + 1, h⟩

/-- `[λ]` is a valid environment irrep for the input `[ς]` with `m` outputs, i.e. the
Littlewood–Richardson (Pieri) coefficient `c^{[m] [λ]}_{[ς]}` equals `1` (p. 22, below (S12)):
`λ_i = ς_i − m_i` with integers `0 ≤ m_i ≤ ς_i − ς_{i+1}` (`ς_{d+1} = −∞`) and `Σ m_i = m`. -/
def IsValidEnv {d : ℕ} (ς lam : YD d) (m : ℕ) : Prop :=
  (∀ i, lam i ≤ ς i) ∧ (∀ i (h : i.val + 1 < d), ς (nextRow i h) ≤ lam i) ∧
    ∑ i, (ς i - lam i) = (m : ℤ)

/-- The removal vector `m_i = ς_i − λ_i` of an environment (p. 22). -/
def removalVec {d : ℕ} (ς lam : YD d) : Fin d → ℤ := fun i => ς i - lam i

/-- The defining condition of the terminal row of Definition 2: `∆_{k,i+1} > m`, with
`∆_{k,d+1} = ∞` (so the last row always qualifies). -/
def IsTerminalCandidate {d : ℕ} (ς : YD d) (k : Fin d) (m : ℕ) (i : Fin d) : Prop :=
  ∀ h : i.val + 1 < d, (m : ℤ) < ς k - ς (nextRow i h)

/-- Definition 2 (p. 4): the terminal row index `i* = min{i | ∆_{k,i+1} > m}`. -/
def terminalRow {d : ℕ} (ς : YD d) (k : Fin d) (m : ℕ) : Fin d :=
  if h : (Finset.univ.filter (IsTerminalCandidate ς k m)).Nonempty then
    (Finset.univ.filter (IsTerminalCandidate ς k m)).min' h
  else k

/-- Definition 2 (Overhang removal rule), Eq. (10), p. 4: the environment diagram
`µ_i = ς_i` (`i < k`), `ς_{i+1}` (`k ≤ i < i*`), `ς_k − m` (`i = i*`), `ς_i` (`i > i*`). -/
def overhangRemoval {d : ℕ} (ς : YD d) (k : Fin d) (m : ℕ) : YD d := fun i =>
  if i < k then ς i
  else if i < terminalRow ς k m then (if h : i.val + 1 < d then ς (nextRow i h) else ς i)
  else if i = terminalRow ς k m then ς k - m
  else ς i

/-! ### Spectra -/

/-- A spectrum (probability vector) sorted in nonincreasing order (Definition 1, p. 2). -/
def IsSortedSpectrum {d : ℕ} (p : Fin d → ℝ) : Prop :=
  Antitone p ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The `k`-th eigenvalue is nondegenerate (Definition 1). -/
def IsNondegAt {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : Prop := ∀ i, i ≠ k → p i ≠ p k

/-- Spectral gap `D_{i,j} = p_i − p_j` (Eq. (11)). -/
def specGap {d : ℕ} (p : Fin d → ℝ) (i j : Fin d) : ℝ := p i - p j

/-- `D_{j,j+1}` (and `0` for the last row, where it is never used). -/
def adjSpecGap {d : ℕ} (p : Fin d → ℝ) (j : Fin d) : ℝ :=
  if h : j.val + 1 < d then p j - p (nextRow j h) else 0

/-- Lemma S5.36, Eq. (S489): `J = {1}` (`k = 1`), `{d − 1}` (`k = d`), `{k − 1, k}` otherwise;
in 0-based indices, the `j ∈ {k − 1, k}` with `j + 1 < d`. -/
def Jset (d : ℕ) (k : Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun j => j.val + 1 < d ∧ (j = k ∨ j.val + 1 = k.val)

/-- Lemma S5.36: `D_{k,min} = min_{j ∈ J} D_{j,j+1}`; for a sorted spectrum this is
`min_{i ≠ k} |D_{k,i}|` (Eq. (14)). (`0` when `J = ∅`, i.e. `d = 1`, where it is undefined.) -/
def DkMin {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : ℝ :=
  if h : (Jset d k).Nonempty then (Jset d k).inf' h (adjSpecGap p) else 0

/-- Corollary S6.4: `∆_{k,min}`, the minimum of the existing adjacent row gaps `∆_{j,j+1}`,
`j ∈ J` (`0` when there is none, i.e. `d = 1`). -/
def rowGapMin {d : ℕ} (ς : YD d) (k : Fin d) : ℤ :=
  if h : (Jset d k).Nonempty then
    (Jset d k).inf' h fun j => if h' : j.val + 1 < d then ς j - ς (nextRow j h') else 0
  else 0

/-- The constant `c = 12` of Lemmas S5.35–S5.36. -/
def cConst : ℝ := 12

/-- Eq. (S492): `N_0 = 8c² D_{k,min}^{−2} ln(4c² D_{k,min}^{−2})`. -/
def thresholdN0 {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : ℝ :=
  8 * cConst ^ 2 / DkMin p k ^ 2 * Real.log (4 * cConst ^ 2 / DkMin p k ^ 2)

/-- Eq. (S492): `N = max(N_0, 2m/D_{k,k+1})` for `k < d`, `N = N_0` for `k = d`. -/
def thresholdN {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (m : ℕ) : ℝ :=
  if k.val + 1 < d then max (thresholdN0 p k) (2 * m / adjSpecGap p k) else thresholdN0 p k

/-- Eq. (S56): the reindexing `σ` moving the target to the last position; this is `σ⁻¹(j)`:
`j` for `j < k`, `j + 1` for `k ≤ j < d − 1`, `k` for `j = d − 1`. -/
def reindexInv {d : ℕ} (k : Fin d) (j : Fin d) : Fin d :=
  if j < k then j
  else if h : j.val + 1 < d then nextRow j h
  else k

/-- Eq. (S56): the reindexed spectrum `q_{σ(i)} = p_i`, i.e. `q_j = p_{σ⁻¹(j)}`; the target
eigenvalue `p_k` sits at the last position. -/
def reindexSpectrum {d : ℕ} (p : Fin d → ℝ) (k : Fin d) : Fin d → ℝ := fun j => p (reindexInv k j)

/-- Normalized row vector `[ς̄] = [ς]/n`. -/
def normalized {d : ℕ} (ς : YD d) (n : ℕ) : Fin d → ℝ := fun i => (ς i : ℝ) / n

/-- Eqs. (S30)–(S31), PDF 24: the gap-separated typical region `R_ϵ` for the spectrum `p`: the
normalized Weyl chamber points whose normalized row gaps are all `≥ ϵ`, with the additional
requirement `ς_d = 0` when `p_d = 0` (for a sorted `p`, `p_d = 0` iff some `p_i = 0`). -/
def typicalRegion {d : ℕ} (p : Fin d → ℝ) (ϵ : ℝ) : Set (Fin d → ℝ) :=
  {x | Antitone x ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (∀ i j, i < j → ϵ ≤ x i - x j) ∧
    ((∃ i, p i = 0) → ∀ i : Fin d, i.val + 1 = d → x i = 0)}

/-- Euclidean distance `‖x − y‖₂`. -/
def l2dist {d : ℕ} (x y : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, (x i - y i) ^ 2)

/-- Rising factorial `x^{\overline{m}} = x (x+1) ⋯ (x+m−1)`. -/
def rising (x : ℝ) (m : ℕ) : ℝ := (ascPochhammer ℝ m).eval x

/-- Falling factorial `x^{\underline{m}} = x (x−1) ⋯ (x−m+1)`. -/
def falling (x : ℝ) (m : ℕ) : ℝ := (descPochhammer ℝ m).eval x

/-! ### F-symbols (Lemma S2.1) and their leading order (Lemma S4.27) -/

/-- `[ς − e_i]` is a valid (mixed) Young diagram: `ς_i − 1 ≥ ς_{i+1}` (`ς_{d+1} = −∞`). -/
def RemovableAt {d : ℕ} (ς : YD d) (i : Fin d) : Prop :=
  ∀ h : i.val + 1 < d, ς (nextRow i h) ≤ ς i - 1

/-- The radicand of the F-symbol, Eq. (S19):
`(1/m) Π_j (ς_i − λ_j + (j − i)) / Π_{j ≠ i} (ς_i − ς_j + (j − i))`. -/
def fSymbolSqFormula {d : ℕ} (ς lam : YD d) (m : ℕ) (i : Fin d) : ℝ :=
  (1 / (m : ℝ)) * (∏ j, ((ς i - lam j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)) /
    ∏ j ∈ Finset.univ.erase i, ((ς i - ς j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)

/-- Eq. (S19): the F-symbol `F[[λ] [m−1] [1]; [ς − e_i] (1⋯m); [ς]]`, the square root of the
radicand when `[ς − e_i]` is a valid diagram, and `0` otherwise. -/
def fSymbol {d : ℕ} (ς lam : YD d) (m : ℕ) (i : Fin d) : ℝ :=
  if RemovableAt ς i then Real.sqrt (fSymbolSqFormula ς lam m i) else 0

/-- Normalized gap `∆̄_{i,j} = x_i − x_j` of a normalized row vector. -/
def nGap {d : ℕ} (x : Fin d → ℝ) (i j : Fin d) : ℝ := x i - x j

/-- Eq. (S236): `A_i([ς̄], R) = (1/R) Π_j (∆̄_{i,j} + R_j) / Π_{j ≠ i} ∆̄_{i,j}` with
`R = Σ_j R_j`. -/
def Acoef {d : ℕ} (x : Fin d → ℝ) (Rv : Fin d → ℝ) (i : Fin d) : ℝ :=
  (1 / ∑ j, Rv j) * (∏ j, (nGap x i j + Rv j)) / ∏ j ∈ Finset.univ.erase i, nGap x i j

/-- The real terminal index `i* = min{i | ∆̄_{k,i+1} > R}` (Eqs. (S177), (S237), (S257); and the
macroscopic `I* = min{i | D_{k,i+1} > R}` of Eqs. (12), (S185), (S266) when `x = p`), with
`∆̄_{k,d+1} = ∞`. -/
def realTerminal {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (R : ℝ) : Fin d :=
  if h : (Finset.univ.filter fun i : Fin d =>
      ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)).Nonempty then
    (Finset.univ.filter fun i : Fin d => ∀ h : i.val + 1 < d, R < x k - x (nextRow i h)).min' h
  else k

/-- Eq. (S237): the overhang removal rates `R^{[µ]}`: `0` above `k`, `∆̄_{i,i+1}` for
`k ≤ i < i*`, `R − ∆̄_{k,i*}` at `i*`, `0` below. -/
def overhangRates {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (R : ℝ) : Fin d → ℝ := fun i =>
  if i < k then 0
  else if i < realTerminal x k R then (if h : i.val + 1 < d then x i - x (nextRow i h) else 0)
  else if i = realTerminal x k R then R - (x k - x (realTerminal x k R))
  else 0

/-- Lemma S4.27: real removal rates `R` are valid for `[ς̄]` when `0 ≤ R_j ≤ ∆̄_{j,j+1}`
(`∆̄_{d,d+1} = ∞`). -/
def IsValidRates {d : ℕ} (x : Fin d → ℝ) (Rv : Fin d → ℝ) : Prop :=
  ∀ j, 0 ≤ Rv j ∧ ∀ h : j.val + 1 < d, Rv j ≤ x j - x (nextRow j h)

/-! ### Main terms of the asymptotic expansions -/

/-- Eq. (S177) (main term `C_R([ς̄])` of Lemmas S4.17–S4.18): with `i* = min{i | ∆̄_{k,i+1} > R}`,
`Π_{i=k+1}^{i*} ∆̄_{k,i} D_{k,i}/(p_k R) · Π_{i ∉ {k,…,i*}} D_{k,i}/(D_{k,i} + p_i R/∆̄_{k,i})`. -/
def mainTermAll {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∏ i ∈ Finset.univ.filter (fun i => k < i ∧ i ≤ realTerminal x k R),
      nGap x k i * specGap p k i / (p k * R)) *
    ∏ i ∈ Finset.univ.filter (fun i => ¬ (k ≤ i ∧ i ≤ realTerminal x k R)),
      specGap p k i / (specGap p k i + p i * R / nGap x k i)

/-- Eq. (S257) (first-order coefficient of Theorem S4.29 and Lemma S4.30):
`Σ_{i ≠ k} p_i/(∆̄_{k,i} D_{k,i}) + Σ_{i=k+1}^{i*} (1/∆̄_{k,i} − 1/R)`. -/
def oneSiteCoeff {d : ℕ} (p : Fin d → ℝ) (k : Fin d) (R : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, p i / (nGap x k i * specGap p k i)) +
    ∑ i ∈ Finset.univ.filter (fun i => k < i ∧ i ≤ realTerminal x k R), (1 / nGap x k i - 1 / R)

/-- Eq. (S165): the intensive prefactor `C_n = (m!/m_k!) Π_{ℓ=k+1}^{i*} 1/(∆̃_{k,ℓ} + 1)^{\overline{m_ℓ}}`,
where `m_ℓ = ς_ℓ − µ_ℓ` are the removals of the overhang rule and `i*` its terminal row. -/
def intensivePrefactor {d : ℕ} (ς : YD d) (k : Fin d) (m : ℕ) : ℝ :=
  (Nat.factorial m : ℝ) / (Nat.factorial (ς k - overhangRemoval ς k m k).toNat : ℝ) *
    ∏ ℓ ∈ Finset.univ.filter (fun ℓ => k < ℓ ∧ ℓ ≤ terminalRow ς k m),
      1 / rising ((shiftedGap ς k ℓ : ℝ) + 1) (ς ℓ - overhangRemoval ς k m ℓ).toNat

/-- Lemma S4.21: `g(x) = x ln x` for `x > 0` and `g(0) = 0` (`Real.log 0 = 0` in Lean). -/
def gEnt (x : ℝ) : ℝ := x * Real.log x

end GeneralQPA


