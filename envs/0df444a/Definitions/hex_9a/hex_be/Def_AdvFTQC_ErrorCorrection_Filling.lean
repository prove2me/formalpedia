-- Prove2me | Definitions.hex_9a.hex_be.Def_AdvFTQC_ErrorCorrection_Filling
-- name    : AdvFTQC_ErrorCorrection_Filling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T08:11:49.627351+00:00
-- url     : https://prove2.me/theorems/9abe921d-d202-5edc-9d0d-64e4fde1ed8e
-- title:
--   Classical code distance, the product-code parity-check matrix, the filling constant $\mu(u,n,d)$ and $|a-B|$
-- statement:
--   * The **distance** of a linear code $C\subseteq\mathbb F_q^N$ is $\min_{c\in C\setminus\{0\}}|c|$ (Definition 3.1), with $|c|$ the Hamming weight.
--   * The **product-code parity-check matrix** (Definition 3.2, p. 19) of $H_i\in\mathbb F_q^{R_i\times N_i}$, $i\in[u]$: $H\in\mathbb F_q^{S\times N}$, $N=\prod_iN_i$, $S=\bigsqcup_iS_i$, $Hx=((I^{\otimes i-1}\otimes H_i\otimes I^{\otimes u-i})x)_{i\in[u]}$.
--   * $|a-B|=\min_{b\in B}|a-b|$ for a word $a$ and a linear code $B$ (p. 41).
--   * The **filling constant** $\mu(u,n,d)=(un\cdot(n/d)^u)^\eta$ (Proposition 3.3, p. 20) for an exponent $\eta$.
--   * `HasFillingBound η` is the conclusion of Proposition 3.3 for the exponent $\eta$: for every finite field $\mathbb F_q$, all $u,n,d\in\mathbb N$ with $1\le d\le n$ and all full-rank $H_i\in\mathbb F_q^{(n-k_i)\times n}$ ($k_i\le n$) whose kernels have distance $\ge d$, every $s\in\mathrm{im}(H)$ has a preimage $x$ with $|x|\le\mu(u,n,d)\,|s|$.
--
--   **Formalization Note** Distances are in $\mathbb N_\infty$; the zero code has distance $\infty$ (the paper's minimum over the empty set is undefined). The row block $S_i=[n_1]\times\dots\times[m_i]\times\dots\times[n_u]$ is encoded as $R_i\times\prod_{j\ne i}N_j$. The real power is `Real.rpow`. `codeDistance`, `ProductCheckRow` and `productParityCheck` repeat mission II's `AdvFTQC.Codes` declarations of the same names (mission II is a draft). `HasFillingBound` carries $d\le n$, the correction of Proposition 3.3 explained in that item.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.1, p. 19; Definition 3.2, p. 19; Proposition 3.3, p. 20; p. 41

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode
import Definitions.hex_86.hex_aa.Def_AdvFTQC_Codes_ProductParityCheck

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-!
# Classical distance, product-code parity checks and the filling constant

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 3.1 (distance, p. 19), Definition 3.2 (p. 19),
Proposition 3.3 (filling constant, p. 20) and the notation `|a − B| = min_{b ∈ B} |a − b|`
(p. 41, footnote 17 p. 62).

`codeDistance`, `ProductCheckRow` and `productParityCheck` are the shared definitions
`AdvFTQC.Codes.codeDistance`, `AdvFTQC.Codes.ProductCheckRow` and
`AdvFTQC.Codes.productParityCheck`, imported here.

**Formalization Note.**
* `|c|` is `hammingNorm c`, the number of nonzero coordinates.
* The distance of a linear code is valued in `ℕ∞`; the zero code has distance `⊤ = ∞` (the paper's
  `min` over the empty set is undefined).
* The row block `S_i = [n_1] × ⋯ × [m_i] × ⋯ × [n_u]` of Definition 3.2 is `R_i × ∏_{j ≠ i} N_j`.
* The filling constant `µ(u, n, d) = (un · (n/d)^u)^η` is a real number, with the real power
  `x ^ η` (`Real.rpow`); the paper uses it for `d ≥ 1`.
* `HasFillingBound η` is the conclusion of Proposition 3.3 for the exponent `η`, over every finite
  field and every instance (the paper's "absolute constant `η`" does not depend on `q`, `u`, `n`,
  `d`). It is stated for `1 ≤ d ≤ n`; see Proposition 3.3 for why `d ≤ n`.
-/

/-- The Hamming distance `|a − B| = min_{b ∈ B} |a − b|` from a word `a` to a linear code `B`
(p. 41; footnote 17, p. 62). The minimum is over a nonempty set (`0 ∈ B`). -/
noncomputable def distToCode {F : Type} [Field F] [DecidableEq F] {N : Type} [Fintype N]
    (a : N → F) (B : Submodule F (N → F)) : ℕ :=
  ⨅ b : B, hammingDist a (b : N → F)

/-- The **filling constant** `µ(u, n, d) = (un · (n/d)^u)^η` of Proposition 3.3 (p. 20), for the
exponent `η`. -/
noncomputable def fillingConst (η : ℝ) (u n d : ℕ) : ℝ :=
  ((u : ℝ) * n * ((n : ℝ) / d) ^ u) ^ η

/-- The conclusion of **Proposition 3.3** (local testability of tensor product codes, [Vid15],
p. 20) for the exponent `η`: for every finite field `F_q`, all `u, n, d ∈ ℕ` with `1 ≤ d ≤ n`, and
all full-rank parity-check matrices `H_i ∈ F_q^{(n−k_i)×n}` (`k_i ≤ n`) of `[n, k_i, d_i ≥ d]_q`
codes `C_i = ker(H_i)`, every `s ∈ im(H)` of the product-code parity-check matrix `H` has a preimage
`x ∈ F_q^N` with `|x| ≤ µ(u, n, d) · |s|`. -/
def HasFillingBound (η : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (u n d : ℕ) (k : Fin u → ℕ)
    (H : ∀ i, Matrix (Fin (n - k i)) (Fin n) F),
    1 ≤ d → d ≤ n → (∀ i, k i ≤ n) → (∀ i, (H i).rank = n - k i) →
    (∀ i, (d : ℕ∞) ≤ AdvFTQC.Codes.codeDistance (LinearMap.ker (H i).mulVecLin)) →
    ∀ s ∈ LinearMap.range (AdvFTQC.Codes.productParityCheck H).mulVecLin,
      ∃ x : (Fin u → Fin n) → F, (AdvFTQC.Codes.productParityCheck H) *ᵥ x = s ∧
        (hammingNorm x : ℝ) ≤ fillingConst η u n d * hammingNorm s

end AdvFTQC.ErrorCorrection


