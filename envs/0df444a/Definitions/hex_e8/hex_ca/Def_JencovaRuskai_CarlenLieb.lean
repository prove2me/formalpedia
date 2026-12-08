-- Prove2me | Definitions.hex_e8.hex_ca.Def_JencovaRuskai_CarlenLieb
-- name    : JencovaRuskai_CarlenLieb
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:39.498496+00:00
-- url     : https://prove2.me/theorems/e8ca014f-3350-552f-8324-bfc586e99c0f
-- title:
--   The Carlen-Lieb functions $\hat\Upsilon_{p,1}$, $\Phi_{(p,1)}$, $\hat\Phi_{(p,1)}$, $\Psi_{(p,1)}$, $\hat\Psi_{(p,1)}$ (Eqs. (47)-(60))
-- statement:
--   * $\hat\Upsilon_{p,1}(K,A)=\inf\{J_p(K,A,X)+\frac1p\operatorname{Tr}X: X>0\}$ (Eq. (47)), the infimum over positive definite $X$.
--   * For blocks $A_k$ (a tuple indexed by a finite set): the block diagonal matrix $\oplus_kA_k=\sum_kA_k\otimes|e_k\rangle\langle e_k|$ (Eq. (54)); $\Phi_{(p,1)}(A_1,A_2,\dots)=\operatorname{Tr}(A_1^p+A_2^p+\cdots)^{1/p}$ (Eq. (55)); $\hat\Phi_{(p,1)}=\frac1{p-1}\big(\Phi_{(p,1)}-\frac1p\sum_k\operatorname{Tr}A_k\big)$ for $p\ne1$ (Eq. (56)) and, by Eq. (59), $\hat\Phi_{(1,1)}=S(\sum_kA_k)-\sum_kS(A_k)+\sum_k\operatorname{Tr}A_k$.
--   * For $A_{12}$ on $\mathcal H_1\otimes\mathcal H_2$: $\Psi_{(p,1)}(A_{12})=\operatorname{Tr}_1(\operatorname{Tr}_2A_{12}^p)^{1/p}$ (Eq. (57)); $\hat\Psi_{(p,1)}=\frac1{p-1}\big(\Psi_{(p,1)}-\frac1p\operatorname{Tr}A_{12}\big)$ for $p\ne1$ (Eq. (58)) and, by Eq. (60), $\hat\Psi_{(1,1)}(A_{12})=S(A_1)-S(A_{12})+\operatorname{Tr}A_{12}$, $A_1=\operatorname{Tr}_2A_{12}$.
--
--   $S(A)=-\operatorname{Tr}A\log A$ is the published `FuchsThesis.Holevo.vnEntropy` (natural logarithm, unnormalized).
--
--   **Formalization Note** $\Phi$ and $\hat\Phi$ are defined by their closed forms (55), (56), (59): the matrix $K$ of Eq. (53) is printed with a factor $\frac1d$ that contradicts its displayed matrix and the identity $K^*A^pK=(\sum_kA_k^p)\otimes|e_1\rangle\langle e_1|$ used right after, so the closed forms (which the paper derives from $K$ without the factor) are the definition. $\hat\Upsilon$ is a real infimum; the statement of Eqs. (51)-(52) asserts that it is bounded below, so the value is the true infimum. The $p=1$ values are the paper's (59)-(60), the limits $p\to1$ of (56), (58).
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Section 4, Eqs. (47)-(60), pp. 16-18

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
import Definitions.hex_3d.hex_7a.Def_FuchsThesis_Holevo_vnEntropy

set_option autoImplicit false

/-!
# The Carlen-Lieb trace functions `Υ̂_{p,1}`, `Φ_(p,1)`, `Φ̂_(p,1)`, `Ψ_(p,1)`, `Ψ̂_(p,1)`

Jenčová and Ruskai, arXiv:0903.2895v4, Section 4, Eqs. (47)-(49) and (53)-(60), pp. 16-18.

`Φ` and `Φ̂` are defined by their closed forms (55), (56) and (59): the paper's `K` of (53)
prints a factor `1/d` that contradicts its displayed matrix and the identity
`K*A^pK = (Σ_k A_k^p) ⊗ |e_1⟩⟨e_1|` used afterwards, so the closed forms are the definition.
`Ψ̂_(1,1)` is (60).
-/

noncomputable section

namespace JencovaRuskai

open Matrix
open scoped ComplexOrder

variable {m n κ : Type} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq m] [DecidableEq n]
  [DecidableEq κ]

/-- Eq. (47), p. 17: `Υ̂_{p,1}(K, A) = inf { J_p(K, A, X) + (1/p) Tr X : X > 0 }`, the infimum
over positive definite `X`. This is a real `⨅`; the milestone stating (51)-(52) asserts that the
set is bounded below, so the value is the true infimum. -/
def upsilonHat (p : ℝ) (K A : Matrix n n ℂ) : ℝ :=
  ⨅ X : {X : Matrix n n ℂ // X.PosDef}, (Jp p K A X.1 + (Matrix.trace X.1).re / p)

/-- `⊕_k A_k = Σ_k A_k ⊗ |e_k⟩⟨e_k|` on `H_1 ⊗ ℂ^κ` (Eq. (54), p. 17): the block diagonal
matrix with blocks `A_k`. Its `Tr_2` is `Σ_k A_k`. -/
def blockDiag (A : κ → Matrix m m ℂ) : Matrix (m × κ) (m × κ) ℂ :=
  fun a b => if a.2 = b.2 then A a.2 a.1 b.1 else 0

/-- Eq. (55), p. 18: `Φ_(p,1)(A_1, A_2, …) = Tr (A_1^p + A_2^p + …)^{1/p}`. -/
def phi (p : ℝ) (A : κ → Matrix m m ℂ) : ℝ :=
  (Matrix.trace (mpow (∑ k, mpow (A k) p) (1 / p))).re

/-- Eqs. (56) and (59), p. 18: `Φ̂_(p,1)(A) = (Φ_(p,1)(A) − (1/p) Σ_k Tr A_k)/(p − 1)` for
`p ≠ 1`, and `Φ̂_(1,1)(A) = S(Σ_k A_k) − S(⊕_k A_k) + Tr ⊕_k A_k
= S(Σ_k A_k) − Σ_k S(A_k) + Σ_k Tr A_k`. -/
def phiHat (p : ℝ) (A : κ → Matrix m m ℂ) : ℝ :=
  if p = 1 then
    FuchsThesis.Holevo.vnEntropy (∑ k, A k) - ∑ k, FuchsThesis.Holevo.vnEntropy (A k) + ∑ k, (Matrix.trace (A k)).re
  else
    (phi p A - (1 / p) * ∑ k, (Matrix.trace (A k)).re) / (p - 1)

/-- Eq. (57), p. 18: `Ψ_(p,1)(A_12) = Tr_1 (Tr_2 A_12^p)^{1/p}`. -/
def psi (p : ℝ) (A : Matrix (m × n) (m × n) ℂ) : ℝ :=
  (Matrix.trace (mpow (WildeQIT.partialTraceRight (mpow A p)) (1 / p))).re

/-- Eqs. (58) and (60), p. 18: `Ψ̂_(p,1)(A_12) = (Ψ_(p,1)(A_12) − (1/p) Tr A_12)/(p − 1)` for
`p ≠ 1`, and `Ψ̂_(1,1)(A_12) = S(A_1) − S(A_12) + Tr A_12` with `A_1 = Tr_2 A_12`. -/
def psiHat (p : ℝ) (A : Matrix (m × n) (m × n) ℂ) : ℝ :=
  if p = 1 then
    FuchsThesis.Holevo.vnEntropy (WildeQIT.partialTraceRight A) - FuchsThesis.Holevo.vnEntropy A + (Matrix.trace A).re
  else
    (psi p A - (1 / p) * (Matrix.trace A).re) / (p - 1)

end JencovaRuskai


