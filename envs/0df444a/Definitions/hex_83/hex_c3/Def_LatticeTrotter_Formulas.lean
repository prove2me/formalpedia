-- Prove2me | Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
-- name    : LatticeTrotter_Formulas
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:16.107462+00:00
-- url     : https://prove2.me/theorems/83c3a437-617d-5578-9566-aec8ef734602
-- title:
--   Even-odd formulas $\mathscr S_1,\mathscr S_2,\mathscr S_{2k}$, canonical product formulas, order, and the local error operators $\mathscr R$, $\mathscr T$
-- statement:
--   For two operators $A$ (the role of $H_{\mathrm{odd}}$) and $B$ (the role of $H_{\mathrm{even}}$):
--
--   - `S1 A B t` $=e^{-itB}e^{-itA}$ (Eq. (1)); `S2 A B t` $=e^{-i\frac t2A}e^{-itB}e^{-i\frac t2A}$ (Eq. (2)).
--   - `suzukiP k` $=p_k=1/(4-4^{1/(2k-1)})$; `S2k A B k` is $\mathscr S_{2k}$ for $k\ge1$: $\mathscr S_2$ for $k=1$ and $\mathscr S_{2k}(t)=\mathscr S_{2k-2}(p_kt)^2\mathscr S_{2k-2}((1-4p_k)t)\mathscr S_{2k-2}(p_kt)^2$ (Eq. (2)).
--   - A canonical product formula (Definition 1) `F : Formula` has $s$ stages and real coefficients $a_j,b_j$ ($j=1,\dots,s$). Stage $\mathscr S_j(t)=e^{-itb_jB}e^{-ita_jA}$, partial products $P_k(t)=\mathscr S_k(t)\cdots\mathscr S_1(t)$ ($P_0=I$), and `F.eval A B t` $=\mathscr S(t)=\mathscr S_s(t)\cdots\mathscr S_1(t)$.
--   - $c_k=a_1+\dots+a_k$, $d_k=b_1+\dots+b_k$ ($c_0=d_0=0$). `F.CoeffBound u`: $\max_j\{|a_j|,|b_j|\}\le u$ (Eq. (9)).
--   - `F.HasOrderFor A B p`: $\mathscr S(t)=e^{-it(A+B)}+O(t^{p+1})$ as $t\to0$ (Eq. (10)) for this pair; `F.HasOrder p`: the same for every pair of Hermitian matrices of every finite dimension (the paper's order as a property of the coefficients, p. S3).
--   - `F.R A B t` $=\mathscr S'(t)-(-iH)\mathscr S(t)$, $H=A+B$ (Theorem 1).
--   - `F.Tloc A B τ` $=-i\sum_{k=1}^s\big(P_{k-1}(\tau)^\dagger(c_kA+d_{k-1}B)P_{k-1}(\tau)-P_k(\tau)^\dagger(c_kA+d_{k-1}B)P_k(\tau)\big)$, the operator of Eq. (36) ($\prod_{l=k-1}^{1}\mathscr S_l^\dagger=P_{k-1}^\dagger$).
-- source:
--   arXiv:1901.00564v2, Eqs. (1)-(2), p. 2; Supplementary Material Definition 1 and Examples 1-3, p. S2 (PDF 9); Theorem 1, p. S4 (PDF 11); Eq. (36), p. S6 (PDF 13)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# Product formulas for `H = A + B`: even-odd/Suzuki formulas and canonical formulas

Childs and Su, arXiv:1901.00564v2: Eqs. (1)-(2), p. 2 (the formulas `S₁`, `S₂`, `S_{2k}`);
Supplementary Material Definition 1 and Examples 1-3, p. S2 (PDF 9); the local error operators
`R`, `T` of Theorem 1 (p. S4, PDF 11) and Eq. (36) (p. S6, PDF 13), with `c_k`, `d_k` of p. S5.

Throughout, `A` plays the role of `H_odd` and `B` that of `H_even` (Eq. (51)), and
`U X t = e^{−itX}`. Ordered products put the later stage on the left:
`S(t) = S_s(t) ⋯ S_2(t) S_1(t)`.
-/

noncomputable section

namespace LatticeTrotter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- First-order formula, Eq. (1): `S₁(t) = e^{−itB} e^{−itA}` (`B = H_even` on the left). -/
def S1 (A B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  U B t * U A t

/-- Second-order formula, Eq. (2): `S₂(t) = e^{−i(t/2)A} e^{−itB} e^{−i(t/2)A}`. -/
def S2 (A B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  U A (t / 2) * U B t * U A (t / 2)

/-- Suzuki's coefficient `p_k = 1/(4 − 4^{1/(2k−1)})` (Eq. (2)). -/
def suzukiP (k : ℕ) : ℝ :=
  1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))

/-- `suzukiAux A B m = S_{2(m+1)}`: `S_2` for `m = 0`, and
`S_{2k}(t) = S_{2k−2}(p_k t)² S_{2k−2}((1 − 4p_k)t) S_{2k−2}(p_k t)²` with `k = m + 2`. -/
def suzukiAux (A B : Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0 => S2 A B
  | m + 1 => fun t =>
      suzukiAux A B m (suzukiP (m + 2) * t) * suzukiAux A B m (suzukiP (m + 2) * t) *
        suzukiAux A B m ((1 - 4 * suzukiP (m + 2)) * t) *
        suzukiAux A B m (suzukiP (m + 2) * t) * suzukiAux A B m (suzukiP (m + 2) * t)

/-- The `(2k)`th-order Suzuki formula `S_{2k}` of Eq. (2), for `k ≥ 1` (`S2k A B 1 = S₂`;
the value at `k = 0` is not used). -/
def S2k (A B : Matrix ι ι ℂ) (k : ℕ) : ℝ → Matrix ι ι ℂ :=
  suzukiAux A B (k - 1)

/-- A canonical product formula (Definition 1): `s` stages with real coefficients
`a_1, …, a_s`, `b_1, …, b_s` (indices from `1`; values of `a`, `b` outside `1..s` are never
used). -/
structure Formula where
  /-- number of stages -/
  s : ℕ
  /-- coefficients of `A` -/
  a : ℕ → ℝ
  /-- coefficients of `B` -/
  b : ℕ → ℝ

namespace Formula

/-- The `j`-th stage operator `S_j(t) = e^{−itb_jB} e^{−ita_jA}`. -/
def stage (F : Formula) (A B : Matrix ι ι ℂ) (j : ℕ) (t : ℝ) : Matrix ι ι ℂ :=
  U B (F.b j * t) * U A (F.a j * t)

/-- Partial products `P_k(t) = S_k(t) ⋯ S_1(t)`, `P_0(t) = I`. -/
def P (F : Formula) (A B : Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0 => fun _ => 1
  | k + 1 => fun t => F.stage A B (k + 1) t * F.P A B k t

/-- The formula `S(t) = S_s(t) ⋯ S_2(t) S_1(t)` (Eq. (8) of the Supplement, Eq. (33)). -/
def eval (F : Formula) (A B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  F.P A B F.s t

/-- `c_k = a_1 + ⋯ + a_k` (`c_0 = 0`). -/
def c (F : Formula) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, F.a j

/-- `d_k = b_1 + ⋯ + b_k` (`d_0 = 0`). -/
def d (F : Formula) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, F.b j

/-- `u` bounds the coefficients (Eq. (9)): `max{|a_1|, …, |a_s|, |b_1|, …, |b_s|} ≤ u`. -/
def CoeffBound (F : Formula) (u : ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 F.s, |F.a j| ≤ u ∧ |F.b j| ≤ u

/-- Order `p` for the pair `(A, B)` (Eq. (10)): `S(t) = e^{−it(A+B)} + O(t^{p+1})` as `t → 0`. -/
def HasOrderFor (F : Formula) (A B : Matrix ι ι ℂ) (p : ℕ) : Prop :=
  (fun t : ℝ => F.eval A B t - U (A + B) t) =O[nhds 0] fun t : ℝ => |t| ^ (p + 1)

/-- Order `p` as a property of the coefficients (p. S3, PDF 10: the condition "holds for any
`H = A + B`"): order `p` for every pair of Hermitian matrices of every finite dimension. -/
def HasOrder (F : Formula) (p : ℕ) : Prop :=
  ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.IsHermitian → B.IsHermitian →
    F.HasOrderFor A B p

/-- `R(t) = S'(t) − (−iH)S(t)` with `H = A + B` (Theorem 1). -/
def R (F : Formula) (A B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  deriv (F.eval A B) t - (-(Complex.I) • (A + B)) * F.eval A B t

/-- The simplified local error operator of Eq. (36):
`T(τ) = −i Σ_{k=1}^{s} ( P_{k−1}(τ)† (c_kA + d_{k−1}B) P_{k−1}(τ)
                       − P_k(τ)† (c_kA + d_{k−1}B) P_k(τ) )`,
where `∏_{l=k−1}^{1} S_l†(τ) = S_1†(τ) ⋯ S_{k−1}†(τ) = P_{k−1}(τ)†`. -/
def Tloc (F : Formula) (A B : Matrix ι ι ℂ) (τ : ℝ) : Matrix ι ι ℂ :=
  -(Complex.I) • ∑ k ∈ Finset.Icc 1 F.s,
    ((F.P A B (k - 1) τ)ᴴ * (((F.c k : ℝ) : ℂ) • A + ((F.d (k - 1) : ℝ) : ℂ) • B) *
        F.P A B (k - 1) τ -
      (F.P A B k τ)ᴴ * (((F.c k : ℝ) : ℂ) • A + ((F.d (k - 1) : ℝ) : ℂ) • B) * F.P A B k τ)

end Formula

end LatticeTrotter


