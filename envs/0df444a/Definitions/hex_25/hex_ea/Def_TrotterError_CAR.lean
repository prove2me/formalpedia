-- Prove2me | Definitions.hex_25.hex_ea.Def_TrotterError_CAR
-- name    : TrotterError_CAR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:50.772141+00:00
-- url     : https://prove2.me/theorems/25ea226a-5e81-5864-8899-21ab0beaa95c
-- title:
--   Fermionic operators (CAR), number and hopping operators, T, U, V of (193), and second-quantized operators with q layers (198)
-- statement:
--   $A_1,\dots,A_n$ satisfy the canonical anticommutation relations $\{A_j,A_k^\dagger\}=\delta_{jk}I$, $\{A_j,A_k\}=0$; $N_j=A_j^\dagger A_j$. $T=\sum_{j,k}t_{jk}A_j^\dagger A_k$, $U=\sum_ju_jN_j$, $V=\sum_{j,k}v_{jk}N_jN_k$. A second-quantized operator is a formal sum $W=\sum_ww_w\cdot w$ over words $w$ in the letters $A_j^\dagger A_k$ and $N_l$ (a finitely supported coefficient vector); it has $q$ layers when every word with nonzero coefficient has at most $q$ letters; $\|\vec w\|_1=\sum|w_w|$; $\|\vec t\|_\infty=\max_{j,k}|t_{jk}|$, $\|\vec u\|_\infty=\max_j|u_j|$.
--
--   **Formalization Note** The published `QuarticGauss390_EigenBound_CAR` (a family of Majorana operators $c_i=c_i^\dagger$) and the not yet published `ImpuritySim.Fermion` (the fixed Jordan–Wigner annihilators) were not reused: Lemma D.3 and Proposition D.4 hold for every family of annihilation operators satisfying the CAR, and neither module provides the formal word sums of (198).
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, (193) and (198), p. 55

import Definitions.hex_a9.hex_6f.Def_TrotterError_Basic

open scoped Matrix.Norms.L2Operator

namespace TrotterError

noncomputable section

/-! # Second-quantized operators (arXiv:1912.08854v3, Appendix D, (193) and (198), p. 55) -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `A_1, …, A_n` (here `A 0, …, A (n−1)`) are fermionic annihilation operators: they satisfy the
canonical anticommutation relations `{A_j, A_k†} = δ_{jk} I` and `{A_j, A_k} = 0`. -/
def IsCAR {n : ℕ} (A : Fin n → Op ι) : Prop :=
  (∀ j k, A j * (A k).conjTranspose + (A k).conjTranspose * A j = if j = k then 1 else 0) ∧
    ∀ j k, A j * A k + A k * A j = 0

/-- The number operator `N_j = A_j† A_j`. -/
def numOp {n : ℕ} (A : Fin n → Op ι) (j : Fin n) : Op ι := (A j).conjTranspose * A j

/-- The hopping operator `A_j† A_k`. -/
def hopOp {n : ℕ} (A : Fin n → Op ι) (j k : Fin n) : Op ι := (A j).conjTranspose * A k

/-- The kinetic operator `T = Σ_{j,k} t_{jk} A_j† A_k` (193). -/
def kinT {n : ℕ} (A : Fin n → Op ι) (t : Fin n → Fin n → ℂ) : Op ι :=
  ∑ j, ∑ k, t j k • hopOp A j k

/-- The potential operator `U = Σ_j u_j N_j` (193). -/
def potU {n : ℕ} (A : Fin n → Op ι) (u : Fin n → ℂ) : Op ι := ∑ j, u j • numOp A j

/-- The potential operator `V = Σ_{j,k} v_{jk} N_j N_k` (193). -/
def potV {n : ℕ} (A : Fin n → Op ι) (v : Fin n → Fin n → ℂ) : Op ι :=
  ∑ j, ∑ k, v j k • (numOp A j * numOp A k)

/-- A letter of a second-quantized word (198): a hopping operator `A_j† A_k` or a number
operator `N_l`. -/
inductive Letter (n : ℕ) where
  | hop (j k : Fin n)
  | num (l : Fin n)
  deriving DecidableEq

/-- The operator of a letter. -/
def Letter.eval {n : ℕ} (A : Fin n → Op ι) : Letter n → Op ι
  | .hop j k => hopOp A j k
  | .num l => numOp A l

/-- The operator of a word: the product of its letters, in order. -/
def wordEval {n : ℕ} (A : Fin n → Op ι) (w : List (Letter n)) : Op ι :=
  (w.map (Letter.eval A)).prod

/-- A second-quantized operator in the form (198): a finitely supported coefficient vector `w`
on words, standing for `W = Σ_word w_word · word`. -/
abbrev SQOp (n : ℕ) := List (Letter n) →₀ ℂ

/-- The operator `W = Σ_word w_word · word` of a formal sum. -/
def SQOp.eval {n : ℕ} (A : Fin n → Op ι) (W : SQOp n) : Op ι :=
  W.sum (fun w c => c • wordEval A w)

/-- `W` has (at most) `q` layers: every word with a nonzero coefficient has at most `q` letters. -/
def SQOp.HasLayers {n : ℕ} (W : SQOp n) (q : ℕ) : Prop := ∀ w ∈ W.support, w.length ≤ q

/-- The vector 1-norm `‖w‖₁ = Σ_word |w_word|` of the coefficients. -/
def SQOp.norm1 {n : ℕ} (W : SQOp n) : ℝ := W.sum (fun _ c => ‖c‖)

/-- The max-norm `‖t‖_∞ = max_{j,k} |t_{jk}|` of a coefficient array (`0` when `n = 0`). -/
def maxNorm2 {n : ℕ} (t : Fin n → Fin n → ℂ) : ℝ :=
  (((Finset.univ : Finset (Fin n × Fin n)).sup (fun jk => ‖t jk.1 jk.2‖₊) : NNReal) : ℝ)

/-- The max-norm `‖u‖_∞ = max_j |u_j|` of a coefficient vector (`0` when `n = 0`). -/
def maxNorm1 {n : ℕ} (u : Fin n → ℂ) : ℝ :=
  (((Finset.univ : Finset (Fin n)).sup (fun j => ‖u j‖₊) : NNReal) : ℝ)

end

end TrotterError


