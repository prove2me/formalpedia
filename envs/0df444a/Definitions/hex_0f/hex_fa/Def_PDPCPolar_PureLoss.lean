-- Prove2me | Definitions.hex_0f.hex_fa.Def_PDPCPolar_PureLoss
-- name    : PDPCPolar_PureLoss
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:59.576717+00:00
-- url     : https://prove2.me/theorems/0ffa809a-f7a7-58a8-b27e-6562e6bf4593
-- title:
--   The pure-loss channel (13) on $\ell^2(\mathbb N)$, the two-mode squeezed state (15), its truncation $\gamma^{(\bar n)}$, and the truncated PDPC
-- statement:
--   * The pure-loss isometry (13) on Fock space: $U_{BE}|n\rangle|0\rangle=\sum_{\ell=0}^n\alpha_{n,\ell}|n-\ell\rangle|\ell\rangle$ with $\alpha_{n,\ell}=\sqrt{\binom n\ell(1-\eta)^\ell\eta^{n-\ell}}$, $\eta\in[0,1]$.
--   * The two-mode squeezed state (15) $|\chi^{(\bar n)}\rangle=(\bar n+1)^{-1/2}\sum_n(\bar n/(\bar n+1))^{n/2}|n\rangle|n\rangle$; the pure state $(I\otimes U_{BE})|\chi^{(\bar n)}\rangle|0\rangle_E$ on $\ell^2(\mathbb N)^{\otimes3}$ and its marginals $\sigma'_B$, $\sigma'_E$ (operators on $\ell^2(\mathbb N)$).
--   * $r=\bar n/(\bar n+1)$; the truncation $|\gamma^{(\bar n)}\rangle=P_A|\chi^{(\bar n)}\rangle/\|P_A|\chi^{(\bar n)}\rangle\|=\sum_{k<d}\sqrt{p_k}|k\rangle|k\rangle$ ($P_A$ the projection onto Fock levels $0,\dots,d-1$).
--   * The PDPC coefficients $\alpha_{x,y}$, $x,y\in\mathbb F_d$ (Fock levels $x,y<d$), and $\sigma_{AB}=I_A\otimes N_B[\gamma^{(\bar n)}]$ (Lemma 3).
--
--   **Formalization Note.** The page fixes only $|\alpha_{n,\ell}|^2$; the standard real nonnegative beam-splitter amplitudes are used. Operators on $\ell^2(\mathbb N)$ are their matrices; entropies of $\sigma'_B,\sigma'_E$ use the published `DepolGaussian.Operators` entropy.
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Sec. 2.5, Eqs. (13)-(15) and "Approximation by truncation", p. 6

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder

noncomputable section

namespace PDPCPolar

/-!
# The pure-loss Bosonic channel, the two-mode squeezed state and its truncation

arXiv:2610.03674v1, Sec. 2.5, Eqs. (13)–(15) and "Approximation by truncation", p. 6.

Fock space `ℓ²(ℕ)` has orthonormal basis `{|n⟩}_{n ∈ ℕ}`; operators on it are their matrices
`Matrix ℕ ℕ ℂ` (`A i j = ⟨i|A|j⟩`), as in the published `DepolGaussian.Operators`, whose
`vnEntropy` (von Neumann entropy in bits of a positive operator on `ℓ²(ι)`, from a spectral
decomposition, valued in `[0, ∞]`) is used for the infinite-dimensional marginals.

* `lossAmp η n ℓ = α_{n,ℓ} = √(C(n,ℓ) (1−η)^ℓ η^{n−ℓ})` for `ℓ ≤ n` (else `0`): the amplitudes of
  the pure-loss isometry (13) `U_BE : |n⟩_B|0⟩_E ↦ ∑_{ℓ=0}^n α_{n,ℓ} |n−ℓ⟩_B|ℓ⟩_E`, transmissivity
  `η ∈ [0, 1]`. The page fixes only `|α_{n,ℓ}|²`; the standard (real, nonnegative) beam-splitter
  amplitudes are used.
* `fockIsoAmp η n b e = ⟨b, e| U_BE |n, 0⟩`.
* `chiAmp nbar n = (n̄+1)^{−1/2} (n̄/(n̄+1))^{n/2}`: `|χ^{(n̄)}⟩ = ∑_n chiAmp n |n⟩_A|n⟩_B` (15).
* `sigmaPrimeVec η n̄ = (I_A ⊗ U_BE) |χ^{(n̄)}⟩|0⟩_E` on `ℓ²(ℕ)^{⊗3}` (the pure state whose `AB`
  marginal is `σ′_AB = I_A ⊗ N_B[χ^{(n̄)}_{AB}]`); `sigmaPrimeB`, `sigmaPrimeE` its `B` and `E`
  marginals. For the pure state, `−H(A|B)_{σ′} = H(B)_{σ′} − H(E)_{σ′}` (proof of Lemma 3, p. 7).
* `rLoss n̄ = r = n̄/(n̄+1)`.
* Truncation (p. 6): `P_A` projects `A` onto Fock levels `0, …, d−1` (`d` prime, `d > n̄`),
  `|γ^{(n̄)}⟩ = P_A|χ^{(n̄)}⟩ / ‖P_A|χ^{(n̄)}⟩‖ = ∑_{k<d} √(pTrunc k) |k⟩|k⟩` with
  `pTrunc k = chiAmp(k)² / ∑_{j<d} chiAmp(j)²` (Fock level `k < d` ↔ `k ∈ F_d`).
* `alphaTrunc η d x y = α_{x,y}` for `x, y ∈ F_d` (Fock levels `x.val`, `y.val`): the coefficients
  of the PDPC channel (7) that the pure-loss channel restricts to on Fock levels `< d` (Lemma 3).
* `sigmaTrunc η n̄ d = σ_AB`, the output of the truncated input `γ^{(n̄)}` (Lemma 3).
-/

/-- `α_{n,ℓ} = √(C(n,ℓ) (1−η)^ℓ η^{n−ℓ})` for `ℓ ≤ n`, else `0` (13). -/
def lossAmp (η : ℝ) (n l : ℕ) : ℝ :=
  if l ≤ n then Real.sqrt ((n.choose l : ℝ) * (1 - η) ^ l * η ^ (n - l)) else 0

/-- `⟨b, e| U_BE |n, 0⟩ = α_{n,e} [b + e = n]` for the pure-loss isometry (13). -/
def fockIsoAmp (η : ℝ) (n b e : ℕ) : ℝ := if b + e = n then lossAmp η n e else 0

/-- Amplitudes of the two-mode squeezed state (15): `(n̄+1)^{−1/2} (n̄/(n̄+1))^{n/2}`. -/
def chiAmp (nbar : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (nbar + 1))⁻¹ * Real.sqrt ((nbar / (nbar + 1)) ^ n)

/-- `(I_A ⊗ U_BE)|χ^{(n̄)}⟩_AB |0⟩_E` on `ℓ²(ℕ)_A ⊗ ℓ²(ℕ)_B ⊗ ℓ²(ℕ)_E`. -/
def sigmaPrimeVec (η nbar : ℝ) (abe : ℕ × ℕ × ℕ) : ℂ :=
  ((chiAmp nbar abe.1 * fockIsoAmp η abe.1 abe.2.1 abe.2.2 : ℝ) : ℂ)

/-- `σ′_B`, the `B` marginal of the pure state `sigmaPrimeVec` (an operator on `ℓ²(ℕ)`). -/
def sigmaPrimeB (η nbar : ℝ) : Matrix ℕ ℕ ℂ :=
  fun b b' => ∑' ae : ℕ × ℕ,
    sigmaPrimeVec η nbar (ae.1, b, ae.2) * star (sigmaPrimeVec η nbar (ae.1, b', ae.2))

/-- `σ′_E`, the `E` marginal of the pure state `sigmaPrimeVec` (an operator on `ℓ²(ℕ)`). -/
def sigmaPrimeE (η nbar : ℝ) : Matrix ℕ ℕ ℂ :=
  fun e e' => ∑' ab : ℕ × ℕ,
    sigmaPrimeVec η nbar (ab.1, ab.2, e) * star (sigmaPrimeVec η nbar (ab.1, ab.2, e'))

/-- `r = n̄/(n̄+1)`. -/
def rLoss (nbar : ℝ) : ℝ := nbar / (nbar + 1)

/-- `p_k` of `|γ^{(n̄)}⟩ = P_A|χ^{(n̄)}⟩/‖P_A|χ^{(n̄)}⟩‖ = ∑_{k<d} √p_k |k⟩|k⟩`. -/
def pTrunc (nbar : ℝ) (d : ℕ) (k : ZMod d) : ℝ :=
  chiAmp nbar k.val ^ 2 / ∑ j ∈ Finset.range d, chiAmp nbar j ^ 2

/-- The PDPC coefficients `α_{x,y}` (`x, y ∈ F_d`, Fock levels `x.val, y.val < d`) of the pure-loss
channel restricted to Fock levels `< d`. -/
def alphaTrunc (η : ℝ) (d : ℕ) (x y : ZMod d) : ℂ := (lossAmp η x.val y.val : ℂ)

/-- `σ_AB = I_A ⊗ N_B[γ^{(n̄)}_{AB}]`, the output of the truncated two-mode squeezed input. -/
def sigmaTrunc (η nbar : ℝ) (d : ℕ) [NeZero d] : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  sigmaAB (alphaTrunc η d) (pTrunc nbar d)

end PDPCPolar


